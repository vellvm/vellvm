# Linux user-mode start file for tests/codegen/run.sh.
	.option norvc
	.text
	.globl _start
_start:
	li a0, 0
	li a1, 0
	call main
	li a7, 93
	ecall
	.globl __cg_oom
__cg_oom:
	li a0, 255
	li a7, 93
	ecall
