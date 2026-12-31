//! The registers of the root complex, of the reset controller of the SoC
//! and of the resistor calibration that the link uses, as offsets in their
//! windows. The names follow the Linux driver of the controller,
//! `pcie-brcmstb.c`, where it has one.
//!
//! Feature: krepi.platform.pi5-pcie

/// The vendor and device ID of the root port.
pub(super) const ID: u32 = 0x0000;
/// The PCI command, low half, and the status, high half, whose bits clear
/// when written as 1.
pub(super) const COMMAND: u32 = 0x0004;
/// The primary, secondary and subordinate bus numbers.
pub(super) const BUSES: u32 = 0x0018;
/// The memory window of the bridge: its base and limit in units of 1 MiB.
pub(super) const BRIDGE_MEMORY: u32 = 0x0020;
/// The PCIe link control, low half, and the link status, high half.
pub(super) const LINK: u32 = 0x00bc;
/// The second PCIe link control, with the target speed.
pub(super) const LINK_CONTROL2: u32 = 0x00dc;
/// `VENDOR_SPECIFIC_REG1`: the byte order of the inbound windows.
pub(super) const VENDOR_SPECIFIC: u32 = 0x0188;
/// `PRIV1_ID_VAL3`: the class code that the root port reports.
pub(super) const CLASS_CODE: u32 = 0x043c;
/// `PRIV1_LINK_CAPABILITY`: the link capability that the root port reports.
pub(super) const LINK_CAPABILITY: u32 = 0x04dc;
/// `PRIV1_ROOT_CAP`: the L1 substates that the root port reports.
pub(super) const ROOT_CAPABILITY: u32 = 0x04f8;
/// `RC_DL_MDIO_ADDR` and `RC_DL_MDIO_WR_DATA`: the PHY behind MDIO.
pub(super) const MDIO_ADDRESS: u32 = 0x1100;
pub(super) const MDIO_DATA: u32 = 0x1104;
/// `RC_PL_REG_PHY_CTL_1`.
pub(super) const PHY_CONTROL1: u32 = 0x1804;
/// `RC_PL_PHY_CTL_15`: the period of the clock of the power management.
pub(super) const PHY_CONTROL15: u32 = 0x184c;
/// `MISC_CTRL`.
pub(super) const MISC_CONTROL: u32 = 0x4008;
/// The bus address of outbound window 0, low and high word; window `i` has
/// its own 8 bytes further each.
pub(super) const OUTBOUND_BUS_LOW: u32 = 0x400c;
pub(super) const OUTBOUND_BUS_HIGH: u32 = 0x4010;
/// `MSI_BAR_CONFIG_LO`: the target of the internal MSI controller.
pub(super) const MSI_BAR: u32 = 0x4044;
/// `RC_CONFIG_RETRY_TIMEOUT`.
pub(super) const CONFIG_RETRY_TIMEOUT: u32 = 0x405c;
/// `PCIE_CTRL`: bit 2 releases PERST#, the reset of RP1; bit 0 requests L23.
pub(super) const CONTROL: u32 = 0x4064;
/// `PCIE_STATUS`: bit 7, root port; bit 5, data link active; bit 4, PHY link
/// up; bit 6, in L23.
pub(super) const STATUS: u32 = 0x4068;
/// `REVISION`.
pub(super) const REVISION: u32 = 0x406c;
/// The base and limit of outbound window 0 on the side of the CPU in units
/// of 1 MiB, and the high words of the two; window `i` lies 4 and 8 bytes
/// further each.
pub(super) const OUTBOUND_BASE_LIMIT: u32 = 0x4070;
pub(super) const OUTBOUND_BASE_HIGH: u32 = 0x4080;
pub(super) const OUTBOUND_LIMIT_HIGH: u32 = 0x4084;
/// `CTRL_1`, `UBUS_CTRL`, `UBUS_TIMEOUT`, `AXI_INTF_CTRL` and
/// `AXI_READ_ERROR_DATA`: the bus of the SoC.
pub(super) const CONTROL1: u32 = 0x40a0;
pub(super) const UBUS_CONTROL: u32 = 0x40a4;
pub(super) const UBUS_TIMEOUT: u32 = 0x40a8;
pub(super) const AXI_CONTROL: u32 = 0x416c;
pub(super) const AXI_READ_ERROR_DATA: u32 = 0x4170;
/// `HARD_DEBUG`: the power of the SerDes and the reference clock.
pub(super) const HARD_DEBUG: u32 = 0x4304;
/// The mask-set registers of the interrupts of the root and of the MSIs.
pub(super) const INTERRUPT_MASK_SET: u32 = 0x4410;
pub(super) const MSI_MASK_SET: u32 = 0x4510;
/// The window on the configuration space that `CONFIG_INDEX` selects.
pub(super) const CONFIG_DATA: u32 = 0x8000;
pub(super) const CONFIG_INDEX: u32 = 0x9000;

/// The outbound windows of the root complex.
pub(super) const OUTBOUND_WINDOWS: u32 = 4;
/// The inbound windows of the root complex.
pub(super) const INBOUND_WINDOWS: u32 = 10;

/// The window of the reset controller for its lines 32 to 63: the writes of
/// 1 that assert and that release a line, and the state of the lines.
pub(super) const RESET_SET: u32 = 0x18;
pub(super) const RESET_CLEAR: u32 = 0x1c;
pub(super) const RESET_STATUS: u32 = 0x20;
/// Line 44, the bridge of this root complex.
pub(super) const RESET_BIT: u32 = 1 << 12;

/// The start bit and the status of the resistor calibration.
pub(super) const RESCAL_START: u32 = 0x0;
pub(super) const RESCAL_STATUS: u32 = 0x8;

/// The offsets of the BAR and of the remap register of inbound window
/// `index`, which lie in two banks.
pub(super) const fn inbound(index: u32) -> (u32, u32) {
    if index < 3 {
        (0x402c + index * 8, 0x40ac + index * 8)
    } else {
        (0x40d4 + (index - 3) * 8, 0x410c + (index - 3) * 8)
    }
}
