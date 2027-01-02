//! The boot bundles of the QEMU test images that boot a root: each root
//! program of the EL0 test harness, built from the user-space workspace,
//! with the directory of the address-space contract before its segments.
//!
//! Feature: krepi.kernel.user-execution
//!
//! [`build`] builds every program of the crate `krepi-harness` with
//! [`build_command`] in `user/`, turns the ELF file of each into a bundle
//! with [`bundle`] and writes it to `user/target/bundles/<program>.bundle`,
//! leaving a file with the same bytes untouched, so that the build of the
//! kernel images, which reads the directory through `KREPI_BUNDLES`, does
//! not run again. The build script of the board crate gives the bundle of
//! a program to the test image of the same name. The QEMU boot suite and
//! `cargo xtask image` call it before they build the kernel images, with
//! that variable naming the directory.
//!
//! A bundle starts with the directory: a header of 64 bytes, `KREPIBB1`,
//! the version 1, the number of entries, the bytes of the directory, the
//! bytes of the bundle, the root entry and 24 reserved bytes, and an entry
//! of 48 bytes for each load segment of the program, a root's segment: the
//! kind 1, the access, 1 for RX, 2 for RO and 3 for RW, by the flags of
//! the segment, the start of its bytes in the bundle, its bytes in the file
//! and in memory, its virtual address and 8 reserved bytes; every field is
//! little-endian. The segments follow, each from the next page boundary in
//! the order of the program headers, and the bundle ends on a page
//! boundary.
//!
//! The programs of children are in the table `CHILDREN`, each after its root. The
//! bundle of such a root has images after the segments: the ELF file of that
//! program, and for `creation` a copy whose load segments all have the flags RWX, which the
//! kernel refuses. The entry of an image has the kind 4, the access and the
//! address 0, and the bytes of the file as both sizes. The program of a child
//! has no bundle of its own.

use crate::Failure;
use crate::elf::{self, LoadSegment};
use crate::qemu_boot::TARGET;
use crate::serial_capture::file_error;
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The crate of the EL0 test harness in the user-space workspace.
pub const HARNESS: &str = "krepi-harness";
/// The variable of the environment that names the directory of the bundles
/// to the build of the kernel images.
pub const VARIABLE: &str = "KREPI_BUNDLES";
/// The directory of the bundles below the repository root.
pub const DIRECTORY: &str = "user/target/bundles";
/// The programs of children, each after the program whose bundle has its images, with the
/// number of the results of [`images`] that the bundle has: the second is the refused copy.
const CHILDREN: [(&str, &str, usize); 4] = [
    ("creation", "creation-child", 2),
    ("budget-schedule", "roles", 1),
    ("process-faults", "roles", 1),
    ("process-end", "roles", 1),
];
/// A page, 4 KiB.
const PAGE: u64 = 0x1000;
/// The bytes of the header of the directory.
const HEADER_BYTES: u64 = 64;
/// The bytes of an entry of the directory.
const ENTRY_BYTES: u64 = 48;

fn require(condition: bool, message: impl FnOnce() -> String) -> Result<(), Failure> {
    if condition {
        Ok(())
    } else {
        Err(Failure::new(message()))
    }
}

/// The access of a root's segment for the flags of its load segment: RX,
/// RO or RW.
fn access(segment: &LoadSegment) -> Result<u32, Failure> {
    match segment.flags & 7 {
        5 => Ok(1),
        4 => Ok(2),
        6 => Ok(3),
        flags => Err(Failure::new(format!(
            "a load segment at {:#x} has the flags {flags:#x}, not RX, RO or RW",
            segment.address
        ))),
    }
}

/// The images of the child whose program is the ELF file `program`: the file, and
/// a copy in which the flags of every load segment are RWX.
fn images(program: Vec<u8>) -> Result<[Vec<u8>; 2], Failure> {
    // The reader has checked that the program headers lie in the file.
    elf::load_segments(&program)?;
    let mut refused = program.clone();
    let field = |at: usize, bytes: usize| {
        (program[at..at + bytes].iter().rev()).fold(0, |value, &byte| value << 8 | byte as usize)
    };
    for header in (0..field(56, 2)).map(|index| field(32, 8) + 56 * index) {
        if field(header, 4) == 1 {
            refused[header + 4] |= 7;
        }
    }
    Ok([program, refused])
}

/// The bundle of the ELF file `program`: its directory, its load segments
/// with bytes in memory and `images`, as the module states. A program without
/// one, a segment that is not page aligned or has no byte in the file, an
/// RX or RO segment whose memory size is not its file size, and flags other
/// than RX, RO and RW are refused.
pub fn bundle(program: &[u8], images: &[Vec<u8>]) -> Result<Vec<u8>, Failure> {
    let (entry, segments) = elf::load_segments(program)?;
    let segments: Vec<LoadSegment> = (segments.into_iter())
        .filter(|segment| segment.memory_bytes > 0)
        .collect();
    require(!segments.is_empty(), || {
        "the program has no load segment".to_string()
    })?;
    let directory = HEADER_BYTES + ENTRY_BYTES * (segments.len() + images.len()) as u64;
    let mut entries = Vec::new();
    let mut end = directory;
    for segment in &segments {
        let access = access(segment)?;
        require(
            segment.address.is_multiple_of(PAGE) && segment.file_bytes >= 1,
            || {
                format!(
                    "the segment at {:#x} is not page aligned or holds no byte",
                    segment.address
                )
            },
        )?;
        require(
            access == 3 || segment.memory_bytes == segment.file_bytes,
            || {
                format!(
                    "the read-only segment at {:#x} has more bytes in memory than in the file",
                    segment.address
                )
            },
        )?;
        let offset = end.next_multiple_of(PAGE);
        end = offset + segment.file_bytes;
        entries.push((1u32, access, offset, *segment, program));
    }
    for image in images {
        let (offset, bytes) = (end.next_multiple_of(PAGE), image.len() as u64);
        end = offset + bytes;
        let whole = LoadSegment {
            flags: 0,
            address: 0,
            offset: 0,
            file_bytes: bytes,
            memory_bytes: bytes,
        };
        entries.push((4, 0, offset, whole, image));
    }
    let length = end.next_multiple_of(PAGE);
    let mut bytes = vec![0; length as usize];
    let mut put = |at: u64, value: &[u8]| {
        bytes[at as usize..at as usize + value.len()].copy_from_slice(value);
    };
    put(0, b"KREPIBB1");
    put(8, &1u32.to_le_bytes());
    put(12, &(entries.len() as u32).to_le_bytes());
    put(16, &directory.to_le_bytes());
    put(24, &length.to_le_bytes());
    put(32, &entry.to_le_bytes());
    for (index, (kind, access, offset, segment, data)) in entries.iter().enumerate() {
        let at = HEADER_BYTES + ENTRY_BYTES * index as u64;
        put(at, &kind.to_le_bytes());
        put(at + 4, &access.to_le_bytes());
        put(at + 8, &offset.to_le_bytes());
        put(at + 16, &segment.file_bytes.to_le_bytes());
        put(at + 24, &segment.memory_bytes.to_le_bytes());
        put(at + 32, &segment.address.to_le_bytes());
        let from = segment.offset as usize;
        put(*offset, &data[from..from + segment.file_bytes as usize]);
    }
    Ok(bytes)
}

/// The command that builds every program of the harness, the Cargo
/// executable first.
pub fn build_command() -> Vec<String> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    [
        cargo.as_str(),
        "build",
        "--locked",
        "--release",
        "--target",
        TARGET,
        "-p",
        HARNESS,
        "--bins",
        "--message-format=json-render-diagnostics",
    ]
    .map(str::to_string)
    .to_vec()
}

/// Builds the programs of the harness in `user/` of the repository `root`
/// and writes their bundles into [`DIRECTORY`], leaving a file with the
/// same bytes untouched: the path of the directory, or why there is none,
/// and the standard error of the build.
pub fn build(root: &Path) -> (Result<PathBuf, Failure>, Vec<u8>) {
    let command = build_command();
    let user = root.join("user");
    let output = Command::new(&command[0])
        .args(&command[1..])
        .current_dir(&user)
        .stdin(Stdio::null())
        .output();
    match output {
        Err(error) => {
            let failure = format!("cannot run {} in {}: {error}", command[0], user.display());
            (Err(Failure::new(failure)), Vec::new())
        }
        Ok(output) if !output.status.success() => {
            let failure = format!(
                "the build of the root programs failed with {}",
                output.status
            );
            (Err(Failure::new(failure)), output.stderr)
        }
        Ok(output) => (write(root, &output.stdout), output.stderr),
    }
}

/// The programs that the Cargo messages `messages` name: the name and the
/// executable of each binary.
fn programs(messages: &str) -> Vec<(String, PathBuf)> {
    let binary = |message: &Value| {
        message["reason"] == "compiler-artifact"
            && (message["target"]["kind"].as_array())
                .is_some_and(|kinds| kinds.contains(&"bin".into()))
    };
    (messages.lines())
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(binary)
        .filter_map(|message| {
            let name = message["target"]["name"].as_str()?.to_string();
            Some((name, PathBuf::from(message["executable"].as_str()?)))
        })
        .collect()
}

/// Writes the bundle of each program that the Cargo messages `messages`
/// name, `<program>.bundle`, into [`DIRECTORY`] of `root`, leaving a file
/// with the same bytes untouched: the path of the directory. The program of a
/// child gives the images of its root, and no bundle.
fn write(root: &Path, messages: &[u8]) -> Result<PathBuf, Failure> {
    let programs = programs(&String::from_utf8_lossy(messages));
    require(!programs.is_empty(), || {
        format!("the build named no program of {HARNESS}")
    })?;
    let directory = root.join(DIRECTORY);
    std::fs::create_dir_all(&directory).map_err(|error| file_error(&directory, error))?;
    let read = |path: &PathBuf| std::fs::read(path).map_err(|error| file_error(path, error));
    let labelled = |name: &str, failure: Failure| Failure::new(format!("{name}: {}", failure.0));
    for (name, program) in &programs {
        if CHILDREN.iter().any(|(_, child, _)| child == name) {
            continue;
        }
        let mut children = Vec::new();
        for (_, child, count) in CHILDREN.iter().filter(|(root, ..)| root == name) {
            let file = programs.iter().find(|(name, _)| name == child);
            let missing = || Failure::new(format!("the build named no program {child}"));
            let (_, file) = file.ok_or_else(missing)?;
            let images = images(read(file)?).map_err(|failure| labelled(child, failure))?;
            children.extend(images.into_iter().take(*count));
        }
        let bundle =
            bundle(&read(program)?, &children).map_err(|failure| labelled(name, failure))?;
        let path = directory.join(format!("{name}.bundle"));
        if std::fs::read(&path).ok().as_deref() != Some(bundle.as_slice()) {
            std::fs::write(&path, &bundle).map_err(|error| file_error(&path, error))?;
        }
    }
    Ok(directory)
}

/// The reader of images of the harness, which the tests compare with [`elf`].
#[cfg(test)]
#[path = "../../user/harness/src/image.rs"]
mod image;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scratch::Scratch;
    use krepi_kernel::address_space::{Directory, EntryKind};
    use serde_json::json;

    /// An ELF file of an AArch64 executable whose entry is `entry` and whose
    /// load segments are `segments`, with the bytes of each segment, at an
    /// offset of two pages for each segment before it and two pages, filled
    /// with its index plus one.
    fn program(entry: u64, segments: &[(u32, u64, u64, u64)]) -> Vec<u8> {
        let mut data = vec![0; 0x2000 * (segments.len() + 1)];
        data[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        data[16..18].copy_from_slice(&2u16.to_le_bytes());
        data[18..20].copy_from_slice(&183u16.to_le_bytes());
        data[24..32].copy_from_slice(&entry.to_le_bytes());
        data[32..40].copy_from_slice(&64u64.to_le_bytes());
        data[54..56].copy_from_slice(&56u16.to_le_bytes());
        data[56..58].copy_from_slice(&(segments.len() as u16).to_le_bytes());
        for (index, (flags, address, file, memory)) in segments.iter().enumerate() {
            let base = 64 + 56 * index;
            let offset = 0x2000 * (index as u64 + 1);
            data[base..base + 4].copy_from_slice(&1u32.to_le_bytes());
            data[base + 4..base + 8].copy_from_slice(&flags.to_le_bytes());
            data[base + 8..base + 16].copy_from_slice(&offset.to_le_bytes());
            data[base + 16..base + 24].copy_from_slice(&address.to_le_bytes());
            data[base + 32..base + 40].copy_from_slice(&file.to_le_bytes());
            data[base + 40..base + 48].copy_from_slice(&memory.to_le_bytes());
            let at = offset as usize;
            data[at..at + *file as usize].fill(index as u8 + 1);
        }
        data
    }

    fn le32(bytes: &[u8], at: usize) -> u32 {
        u32::from_le_bytes(bytes[at..at + 4].try_into().expect("four bytes"))
    }

    fn le64(bytes: &[u8], at: usize) -> u64 {
        u64::from_le_bytes(bytes[at..at + 8].try_into().expect("eight bytes"))
    }

    /// The bundle of a program of an RX, an RO and an RW segment holds the
    /// directory of the contract, each segment from its own page and zeros: a
    /// program without images has no other byte in its bundle.
    #[test]
    fn a_bundle_holds_the_directory_and_each_segment_from_its_own_page() {
        let segments = [
            (5, 0x40_0000_1000, 0x1234, 0x1234),
            (4, 0x40_0000_3000, 0x24, 0x24),
            (6, 0x40_0000_4000, 0x8, 0x208),
        ];
        let bundle = bundle(&program(0x40_0000_1000, &segments), &[]).unwrap();
        assert_eq!(bundle.len(), 0x5000);
        assert_eq!(&bundle[..8], b"KREPIBB1");
        assert_eq!((le32(&bundle, 8), le32(&bundle, 12)), (1, 3));
        assert_eq!(le64(&bundle, 16), 64 + 3 * 48);
        assert_eq!(le64(&bundle, 24), 0x5000);
        assert_eq!(le64(&bundle, 32), 0x40_0000_1000);
        assert!(bundle[40..64].iter().all(|&byte| byte == 0));
        let expected = [
            (1, 0x1000, 0x1234, 0x1234, 0x40_0000_1000),
            (2, 0x3000, 0x24, 0x24, 0x40_0000_3000),
            (3, 0x4000, 0x8, 0x208, 0x40_0000_4000),
        ];
        for (index, (access, offset, file, memory, address)) in expected.into_iter().enumerate() {
            let at = 64 + 48 * index;
            assert_eq!((le32(&bundle, at), le32(&bundle, at + 4)), (1, access));
            assert_eq!(
                [le64(&bundle, at + 8), le64(&bundle, at + 16)],
                [offset, file]
            );
            assert_eq!(
                [le64(&bundle, at + 24), le64(&bundle, at + 32)],
                [memory, address]
            );
            assert_eq!(le64(&bundle, at + 40), 0);
            let bytes = &bundle[offset as usize..(offset + file) as usize];
            assert!(bytes.iter().all(|&byte| byte == index as u8 + 1));
        }
        for gap in [208..0x1000, 0x2234..0x3000, 0x3024..0x4000, 0x4008..0x5000] {
            assert!(bundle[gap].iter().all(|&byte| byte == 0));
        }
    }

    /// The images follow the segments: the ELF file of the child, and a copy that
    /// differs in the flags of its load segments alone. The harness finds both by the
    /// directory, and reads from each the segments that the ELF reader of the host
    /// gives, in whole pages.
    #[test]
    fn the_images_of_a_child_follow_the_segments_and_the_harness_reads_them() {
        let segments = [
            (5, 0x40_2000_0000, 0x1234, 0x1234),
            (4, 0x40_2000_2000, 0x1000, 0x1000),
            (6, 0x40_2000_3000, 0x8, 0x1208),
            (4, 0x40_2000_2000, 0x24, 0x24),
        ];
        let mut child = program(0x40_2000_0000, &segments);
        // The last program header is that of a note, no load segment.
        child[64 + 56 * 3] = 4;
        child.extend([7; 5]);
        let images = images(child.clone()).unwrap();
        assert!(images[0] == child);
        for header in [64, 120, 176] {
            child[header + 4] = 7;
        }
        assert!(images[1] == child);
        // The segment has the page 1, and each image, of 10 pages and 5 bytes, 11 pages.
        let root = program(0x40_0000_1000, &[(5, 0x40_0000_1000, 0x10, 0x10)]);
        let mut expected = bundle(&root, &[]).unwrap();
        (expected[12], expected[16]) = (3, 208);
        expected[24..32].copy_from_slice(&u64::to_le_bytes(0x1_8000));
        for (at, image) in [(112, &images[0]), (160, &images[1])] {
            let (offset, length) = (expected.len() as u64, image.len() as u64);
            for (field, word) in [4, offset, length, length].into_iter().enumerate() {
                expected[at + 8 * field..][..8].copy_from_slice(&u64::to_le_bytes(word));
            }
            expected.extend(image);
            expected.resize(expected.len().next_multiple_of(0x1000), 0);
        }
        let bundle = bundle(&root, &images).unwrap();
        assert!(bundle == expected);
        // The core accepts the bundle, here at the address 0, and gives both images.
        let directory = Directory::parse(&bundle, 0).unwrap();
        for (index, offset) in [(1, 0x2000), (2, 0xd000)] {
            let entry = directory.entry(index).unwrap();
            let form = (entry.kind, entry.offset, entry.file_bytes);
            assert_eq!(form, (EntryKind::Image, offset, images[0].len() as u64));
        }
        let found: Vec<_> = image::images(&bundle).collect();
        assert!(found == [(1, &images[0][..]), (2, &images[1][..])]);
        for (_, file) in found {
            let loads = elf::load_segments(file).unwrap().1.into_iter().map(|load| {
                let memory = load.memory_bytes.next_multiple_of(PAGE);
                let writable = load.flags & 2 != 0;
                let bytes = if writable { load.file_bytes } else { memory };
                [load.offset, bytes, load.address, memory, load.flags.into()]
            });
            assert!(image::load_segments(file).eq(loads));
        }
    }

    /// Segments that the contract does not admit are refused: writable and
    /// executable flags, an unaligned address, an RO segment with more
    /// bytes in memory than in the file, and no byte in the file.
    #[test]
    fn segments_that_the_directory_does_not_admit_are_refused() {
        for segment in [
            (7, 0x40_0000_1000, 0x10, 0x10),
            (5, 0x40_0000_1800, 0x10, 0x10),
            (4, 0x40_0000_1000, 0x10, 0x20),
            (6, 0x40_0000_1000, 0, 0x20),
        ] {
            assert!(bundle(&program(0x40_0000_1000, &[segment]), &[]).is_err());
        }
        assert!(bundle(&program(0x40_0000_1000, &[]), &[]).is_err());
    }

    /// Each program that the messages of the build name gets a bundle of
    /// its own, named after it, that of a root with children with the images of their
    /// program, without which it is refused; an artifact that is no binary and the program
    /// of a child get none. The bundle of `creation` alone has the refused copy.
    #[test]
    fn each_program_gets_a_bundle_of_its_own() {
        let scratch = Scratch::new("bundles");
        let first = program(0x40_0000_1000, &[(5, 0x40_0000_1000, 0x10, 0x10)]);
        let second = program(0x40_0000_2000, &[(5, 0x40_0000_2000, 0x20, 0x20)]);
        let message = |kind: &str, name: &str, data: &[u8]| {
            let executable = scratch.write(name, data).display().to_string();
            let target = json!({"kind": [kind], "name": name});
            json!({"reason": "compiler-artifact", "target": target, "executable": executable})
        };
        let messages = [
            message("lib", "krepi_harness", &first),
            message("bin", "root-boot", &first),
            message("bin", "two-processes", &second),
            message("bin", "creation-child", &second),
            message("bin", "roles", &second),
            message("bin", "creation", &first),
            message("bin", "budget-schedule", &first),
        ]
        .map(|message| message.to_string());
        let directory = write(scratch.root(), messages.join("\n").as_bytes()).unwrap();
        assert_eq!(directory, scratch.root().join(DIRECTORY));
        let mut names: Vec<_> = (std::fs::read_dir(&directory).unwrap())
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        let expected = ["budget-schedule", "creation", "root-boot", "two-processes"];
        assert_eq!(names, expected.map(|name| format!("{name}.bundle")));
        let children = images(second.clone()).unwrap();
        let expected = [(&first, 1), (&first, 2), (&first, 0), (&second, 0)];
        for (name, (data, count)) in names.iter().zip(expected) {
            let written = std::fs::read(directory.join(name)).unwrap();
            assert!(written == bundle(data, &children[..count]).unwrap());
        }
        assert!(write(scratch.root(), messages[5].as_bytes()).is_err());
        assert!(write(scratch.root(), b"").is_err());
    }

    /// The build command builds every program of the harness for the
    /// bare-metal target.
    #[test]
    fn the_build_command_names_the_programs_of_the_harness() {
        let command = build_command();
        assert_eq!(
            command[1..],
            [
                "build",
                "--locked",
                "--release",
                "--target",
                TARGET,
                "-p",
                HARNESS,
                "--bins",
                "--message-format=json-render-diagnostics",
            ]
        );
    }
}
