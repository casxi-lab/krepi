/*
 * The link script of the root programs of the EL0 test harness.
 *
 * Feature: krepi.kernel.user-execution
 *
 * A root program is linked at the start of the root image range of the
 * address-space contract, 0x40_0000_1000, with `_start` its first byte,
 * the root entry. Its code, its read-only data and its writable data are
 * three load segments, RX, RO and RW, each from a page boundary, which the
 * bundle tool of the repository turns into the root's segments of a boot
 * bundle; the zeroed data follow the writable data in the RW segment, with
 * no bytes in the file. For the program of a child the build script writes
 * the start of the image window in place of that address.
 */

ENTRY(_start)
EXTERN(_start)

PHDRS
{
    text PT_LOAD FLAGS(5);
    rodata PT_LOAD FLAGS(4);
    data PT_LOAD FLAGS(6);
}

SECTIONS
{
    . = 0x4000001000;
    .text : {
        KEEP(*(.text.start))
        *(.text .text.*)
    } :text

    . = ALIGN(4096);
    .rodata : {
        *(.rodata .rodata.*)
    } :rodata
    .note.gnu.build-id : {
        *(.note.gnu.build-id)
    } :rodata

    . = ALIGN(4096);
    .data : {
        *(.data .data.*)
        *(.data.rel.ro .data.rel.ro.*)
        *(.got .got.*)
    } :data
    .bss (NOLOAD) : {
        *(.bss .bss.*)
        *(COMMON)
    } :data

    /DISCARD/ : {
        *(.eh_frame .eh_frame_hdr .comment)
    }
}

ASSERT(_start == 0x4000001000, "the root entry is not the first byte of the code")
