/* Feature: krepi.platform.pi5-boot */
/* The layout of the Raspberry Pi 5 default image and of its test builds. The
 * firmware loads the flat image at kernel_address, 0x80000, as config.txt
 * sets it, and the device tree at device_tree_address, 0x1000_0000. The
 * image with its BSS and stack, and later its boot bundle, must end at or
 * below the device tree: the window [0x8_0000, 0x1000_0000) is the window
 * of the image. The exception vectors follow the cold entry, aligned to the
 * 2 KiB that VBAR_EL1 requires. The build-id note starts the read-only data
 * at a page boundary, which the location counter takes before the section,
 * so that the note keeps its own alignment of 4, which tools that read
 * notes require. */
ENTRY(_start)
MEMORY { RAM (rwx) : ORIGIN = 0x80000, LENGTH = 0xff80000 }
PHDRS {
    text PT_LOAD FLAGS(5);
    rodata PT_LOAD FLAGS(4);
    data PT_LOAD FLAGS(6);
}
SECTIONS {
    . = ORIGIN(RAM);
    .text : ALIGN(4096) {
        __text_start = .;
        KEEP(*(.text.boot))
        KEEP(*(.text.vectors))
        *(.text .text.*)
        . = ALIGN(4096);
        __text_end = .;
    } > RAM :text
    . = ALIGN(4096);
    .note.gnu.build-id : {
        __rodata_start = .;
        __build_id_start = .;
        KEEP(*(.note.gnu.build-id))
        __build_id_end = .;
    } > RAM :rodata
    .rodata : ALIGN(4096) {
        *(.rodata .rodata.*)
        . = ALIGN(4096);
        __rodata_end = .;
    } > RAM :rodata
    .data : ALIGN(4096) {
        *(.data .data.*)
        *(.got .got.*)
    } > RAM :data
    .bss (NOLOAD) : ALIGN(4096) {
        __bss_start = .;
        *(.bss .bss.*)
        *(COMMON)
        . = ALIGN(4096);
        __bss_end = .;
    } > RAM :data
    .stack (NOLOAD) : ALIGN(4096) {
        __stack_guard = .;
        . += 4096;
        __stack_bottom = .;
        . += 64K;
        __stack_top = .;
    } > RAM :data
    __image_end = .;
    /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
}
ASSERT(_start == ORIGIN(RAM), "entry must be the first instruction")
ASSERT((__exception_vectors & 0x7ff) == 0, "VBAR requires 2 KiB alignment")
ASSERT((__rodata_start & 0xfff) == 0, "read-only data must be page aligned")
ASSERT((__stack_bottom & 0xfff) == 0, "stack must be page aligned")
ASSERT((__stack_top & 0xfff) == 0, "stack end must be page aligned")
ASSERT(__image_end <= 0x10000000, "image exceeds its window below the device tree")

ASSERT(__build_id_end - __build_id_start == 36, "SHA-1 GNU build-id note must be 36 bytes")
