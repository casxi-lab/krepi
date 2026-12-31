//! The memory windows of a PCI host bridge in the device tree: spans of PCI
//! memory with their tags, the `ranges` of the bridge, and the translation
//! of a span to the addresses of the bus above the bridge.
//!
//! Feature: krepi.platform.pi5-pcie
//!
//! A PCI address takes three cells, a tag and 64 bits of address, which the
//! address maps of the fdt component refuse: they read addresses of one or
//! two cells. The tag names the address space and says whether the memory
//! is prefetchable, as the PCI binding of Open Firmware defines it, and a
//! translation never drops it: a request goes only through a window of its
//! own tag. The module reads the `ranges` of a bridge with two address and
//! two size cells above it. It reads no configuration or I/O space, assigns
//! no base address register, and takes nothing from `dma-ranges`, which
//! describe what a device reaches and not the CPU.

use krepi_kernel::fdt::{Error, Span, cells_u64};

use super::controller::word;

/// The bytes of a window of `ranges`: three cells of PCI address, two of
/// parent address and two of size.
const STRIDE: usize = 28;

/// The most windows of a bridge.
pub const MAX_RANGES: usize = 16;

/// The bit of a tag that marks prefetchable memory.
const PREFETCHABLE: u32 = 1 << 30;

/// The space of a PCI memory address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Space {
    /// Memory below 4 GiB.
    Memory32,
    /// Memory at any 64-bit address.
    Memory64,
}

/// A span of PCI memory with its tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PciSpan {
    /// The address space.
    pub space: Space,
    /// Whether the memory is prefetchable.
    pub prefetchable: bool,
    /// The PCI addresses.
    pub span: Span,
}

impl PciSpan {
    /// The `size` bytes from the PCI address of the three cells `address`:
    /// another length, or a tag of configuration or I/O space or with an
    /// aliased, non-relocatable, bus, device, function or register bit,
    /// `BadProperty`; a span that leaves 64 bits, or 32 bits in 32-bit
    /// memory, `Overflow`; a size of 0, `EmptyRegion`.
    pub fn decode(address: &[u8], size: u64) -> Result<PciSpan, Error> {
        if address.len() != 12 {
            return Err(Error::BadProperty);
        }
        let tag = word(&address[..4])?;
        let space = match tag & !PREFETCHABLE {
            0x0200_0000 => Space::Memory32,
            0x0300_0000 => Space::Memory64,
            _ => return Err(Error::BadProperty),
        };
        let result = PciSpan {
            space,
            prefetchable: tag & PREFETCHABLE != 0,
            span: Span::new(cells_u64(&address[4..], 2)?, size)?,
        };
        result.validate()?;
        Ok(result)
    }

    /// The span is not empty and lies within its space: `EmptyRegion` or
    /// `Overflow`.
    fn validate(self) -> Result<(), Error> {
        if self.span.size == 0 {
            return Err(Error::EmptyRegion);
        }
        if self.span.end()? > 1 << 32 && self.space == Space::Memory32 {
            return Err(Error::Overflow);
        }
        Ok(())
    }
}

/// A window of a bridge: PCI memory and the addresses of the parent bus
/// that reach it, of the same size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Window {
    /// The PCI memory.
    pub pci: PciSpan,
    /// The addresses of the parent bus.
    pub parent: Span,
}

/// The windows of the `ranges` of a bridge, which [`Ranges::new`] checked.
#[derive(Clone, Copy, Debug)]
pub struct Ranges<'a> {
    /// The value, a whole number of windows.
    bytes: &'a [u8],
}

impl<'a> Ranges<'a> {
    /// The windows of the `ranges` value `bytes`, none for an absent
    /// property. An absent or empty value is `Unmapped`: an empty `ranges`
    /// means that both sides share their addresses, which two encodings of
    /// an address cannot. A value that is not a whole number of windows,
    /// `BadProperty`; more than [`MAX_RANGES`], `LimitExceeded`; then the
    /// errors of [`PciSpan::decode`] and a parent span that leaves 64 bits,
    /// `Overflow`, for each window in order; and two windows that share a
    /// PCI or a parent address, whatever their tags, `Overlap`: the tags
    /// are classes of allocation, not separate memories.
    pub fn new(bytes: Option<&'a [u8]>) -> Result<Ranges<'a>, Error> {
        let bytes = bytes.unwrap_or(&[]);
        if bytes.is_empty() {
            return Err(Error::Unmapped);
        }
        if !bytes.len().is_multiple_of(STRIDE) {
            return Err(Error::BadProperty);
        }
        if bytes.len() / STRIDE > MAX_RANGES {
            return Err(Error::LimitExceeded);
        }
        let ranges = Ranges { bytes };
        for (index, current) in ranges.windows().enumerate() {
            let current = current?;
            for earlier in ranges.windows().take(index) {
                let earlier = earlier?;
                if overlaps(current.pci.span, earlier.pci.span)
                    || overlaps(current.parent, earlier.parent)
                {
                    return Err(Error::Overlap);
                }
            }
        }
        Ok(ranges)
    }

    /// The windows, in the order of the value.
    pub fn windows(self) -> impl Iterator<Item = Result<Window, Error>> + 'a {
        self.bytes.as_chunks::<STRIDE>().0.iter().map(|entry| {
            let size = cells_u64(&entry[20..], 2)?;
            Ok(Window {
                pci: PciSpan::decode(&entry[..12], size)?,
                parent: Span::new(cells_u64(&entry[12..20], 2)?, size)?,
            })
        })
    }

    /// `request` as addresses of the parent bus, through the one window of
    /// its tag that holds all of it: a request of size 0, `EmptyRegion`;
    /// one that leaves its space, `Overflow`; no such window, `Unmapped`,
    /// also when two adjacent windows hold it together.
    pub fn to_parent(self, request: PciSpan) -> Result<Span, Error> {
        request.validate()?;
        for window in self.windows() {
            let Window { pci, parent } = window?;
            if pci.space == request.space
                && pci.prefetchable == request.prefetchable
                && pci.span.contains(request.span)?
            {
                let offset = request.span.start - pci.span.start;
                return Span::new(parent.start + offset, request.span.size);
            }
        }
        Err(Error::Unmapped)
    }
}

/// Whether `a` and `b`, whose ends fit in 64 bits, share an address.
fn overlaps(a: Span, b: Span) -> bool {
    a.start < b.start + b.size && b.start < a.start + a.size
}
