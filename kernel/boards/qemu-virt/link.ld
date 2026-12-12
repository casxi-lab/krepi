/* Feature: krepi.platform.qemu-virt-boot */
/* The layout of the QEMU virt images: the default image and the test images.
 * The runner gives QEMU virt 128 MiB of RAM at 0x4000_0000, which is also
 * QEMU's default. The image starts 2 MiB above it and leaves the first 2 MiB
 * to the device tree that QEMU places at the start of RAM: QEMU 11.1.2 builds
 * a device tree of 1 MiB and leaves it out when the image leaves too little
 * room. The exception vectors follow the cold entry, aligned to the 2 KiB
 * that VBAR_EL1 requires. The build-id note starts the read-only data at a
 * page boundary, which the location counter takes before the section, so
 * that the note keeps its own alignment of 4, which tools that read notes
 * require. The boot bundle of a test image that boots the root follows the
 * end of the image, page aligned, read-only and in a segment of its own;
 * in the other images it is empty and its symbols equal __image_end. */
ENTRY(_start)
MEMORY { RAM (rwx) : ORIGIN = 0x40200000, LENGTH = 0x07e00000 }
PHDRS {
    text PT_LOAD FLAGS(5);
    rodata PT_LOAD FLAGS(4);
    data PT_LOAD FLAGS(6);
    bundle PT_LOAD FLAGS(4);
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
    .boot_bundle : ALIGN(4096) {
        __boot_bundle_start = .;
        KEEP(*(.boot_bundle))
        . = ALIGN(4096);
        __boot_bundle_end = .;
    } > RAM :bundle
    /DISCARD/ : { *(.eh_frame .eh_frame_hdr) }
}
ASSERT(_start == ORIGIN(RAM), "entry must be the first instruction")
ASSERT((__exception_vectors & 0x7ff) == 0, "VBAR requires 2 KiB alignment")
ASSERT((__rodata_start & 0xfff) == 0, "read-only data must be page aligned")
ASSERT((__stack_bottom & 0xfff) == 0, "stack must be page aligned")
ASSERT((__stack_top & 0xfff) == 0, "stack end must be page aligned")
ASSERT(__image_end <= ORIGIN(RAM) + LENGTH(RAM), "image exceeds minimum guest RAM")
ASSERT(__boot_bundle_start == __image_end, "the boot bundle must follow the image")
ASSERT(__boot_bundle_end <= ORIGIN(RAM) + LENGTH(RAM), "boot bundle exceeds minimum guest RAM")

ASSERT(__build_id_end - __build_id_start == 36, "SHA-1 GNU build-id note must be 36 bytes")
