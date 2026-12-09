# The three stub instructions that start every image (RISCV/Layout.v).
	.option norvc
	.option norelax
	.text
	.globl _start
_start:
	jal ra, main
__cg_halt:
	j __cg_halt
	.globl __cg_oom
__cg_oom:
	j __cg_oom
