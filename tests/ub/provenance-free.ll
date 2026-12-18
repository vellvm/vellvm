; The provenance of the argument of free.
;
; LangRef (free): the argument must be the pointer that the allocator
; returned.  So it is the start of a heap block and has the provenance of
; that block: an address alone does not free.  A pointer made by inttoptr
; frees a block that it may stand for (provenance RFC), and stands for that
; block afterwards.
; See also provenance-rfc.ll and the double-free cases of the heap tests.

declare ptr @malloc(i64)
declare void @free(ptr)

; A pointer of another object, moved to the start of the block.
define i32 @free_with_other_provenance() {
  %a = alloca i8
  %h = call ptr @malloc(i64 4)
  %ai = ptrtoaddr ptr %a to i64
  %hi = ptrtoaddr ptr %h to i64
  %d = sub i64 %hi, %ai
  %g = getelementptr i8, ptr %a, i64 %d
  call void @free(ptr %g)                         ; <- UB @free_with_other_provenance
  ret i32 0
}

; ASSERT UB 21: call i32 @free_with_other_provenance()

; The same from another heap block.
define i32 @free_with_other_block() {
  %a = call ptr @malloc(i64 4)
  %h = call ptr @malloc(i64 4)
  %ai = ptrtoaddr ptr %a to i64
  %hi = ptrtoaddr ptr %h to i64
  %d = sub i64 %hi, %ai
  %g = getelementptr i8, ptr %a, i64 %d
  call void @free(ptr %g)                         ; <- UB @free_with_other_block
  ret i32 0
}

; ASSERT UB 35: call i32 @free_with_other_block()

; The block was never exposed: no inttoptr pointer stands for it.
define i32 @free_unexposed() {
  %h = call ptr @malloc(i64 4)
  %hi = ptrtoaddr ptr %h to i64
  %r = inttoptr i64 %hi to ptr
  call void @free(ptr %r)                         ; <- UB @free_unexposed
  ret i32 0
}

; ASSERT UB 46: call i32 @free_unexposed()

; Exposed: the pointer of inttoptr frees it.
define i32 @free_exposed_ok() {
  %h = call ptr @malloc(i64 4)
  store i32 7, ptr %h
  %hi = ptrtoint ptr %h to i64
  %r = inttoptr i64 %hi to ptr
  %v = load i32, ptr %h
  call void @free(ptr %r)
  ret i32 %v
}

; ASSERT EQ: i32 7 = call i32 @free_exposed_ok()

; free fixes the choice: the pointer stands for the block it freed, and
; cannot access another exposed object afterwards.
define i32 @free_fixes_the_choice() {
  %a = alloca i32
  store i32 5, ptr %a
  %h = call ptr @malloc(i64 4)
  %ai = ptrtoint ptr %a to i64
  %hi = ptrtoint ptr %h to i64
  %r = inttoptr i64 %hi to ptr
  call void @free(ptr %r)
  %d = sub i64 %ai, %hi
  %g = getelementptr i8, ptr %r, i64 %d
  %v = load i32, ptr %g                           ; <- UB @free_fixes_the_choice
  ret i32 %v
}

; ASSERT UB 77: call i32 @free_fixes_the_choice()

; ... and the other way: after an access to %a, it does not free %h.
define i32 @access_fixes_the_choice() {
  %a = alloca i32
  store i32 5, ptr %a
  %h = call ptr @malloc(i64 4)
  %ai = ptrtoint ptr %a to i64
  %hi = ptrtoint ptr %h to i64
  %r = inttoptr i64 %ai to ptr
  %v = load i32, ptr %r
  %d = sub i64 %hi, %ai
  %g = getelementptr i8, ptr %r, i64 %d
  call void @free(ptr %g)                         ; <- UB @access_fixes_the_choice
  ret i32 %v
}

; ASSERT UB 94: call i32 @access_fixes_the_choice()

; A pointer made before the free does not free a later block.
define i32 @free_twice_through_inttoptr() {
  %h = call ptr @malloc(i64 4)
  %hi = ptrtoint ptr %h to i64
  %r = inttoptr i64 %hi to ptr
  call void @free(ptr %r)
  call void @free(ptr %r)                         ; <- UB @free_twice_through_inttoptr
  ret i32 0
}

; ASSERT UB 106: call i32 @free_twice_through_inttoptr()

; The start of the block, reached from inside it with its own provenance.
define i32 @free_back_at_start_ok() {
  %h = call ptr @malloc(i64 8)
  %g = getelementptr i8, ptr %h, i64 4
  %b = getelementptr i8, ptr %g, i64 -4
  call void @free(ptr %b)
  ret i32 1
}

; ASSERT EQ: i32 1 = call i32 @free_back_at_start_ok()

; An empty heap block.
;
; malloc(0) may return a block with no bytes.  No access to it is defined,
; but it is a block: it is freed once, and no other block of the heap
; starts at its address, so that free, which is given nothing but the
; address, frees one block.

; Two empty blocks are at different addresses.
define i32 @empty_blocks_distinct() {
  %a = call ptr @malloc(i64 0)
  %b = call ptr @malloc(i64 0)
  %c = icmp ne ptr %a, %b
  %r = zext i1 %c to i32
  ret i32 %r
}

; ASSERT EQ: i32 1 = call i32 @empty_blocks_distinct()

; A later block does not start at the address of an empty one.
define i32 @block_after_empty_distinct() {
  %a = call ptr @malloc(i64 0)
  %b = call ptr @malloc(i64 4)
  %c = icmp ne ptr %a, %b
  %r = zext i1 %c to i32
  ret i32 %r
}

; ASSERT EQ: i32 1 = call i32 @block_after_empty_distinct()

define i32 @store_to_empty_block() {
  %a = call ptr @malloc(i64 0)
  store i8 1, ptr %a                              ; <- UB @store_to_empty_block
  ret i32 0
}

; ASSERT UB 154: call i32 @store_to_empty_block()

define i32 @free_empty_ok() {
  %a = call ptr @malloc(i64 0)
  call void @free(ptr %a)
  ret i32 1
}

; ASSERT EQ: i32 1 = call i32 @free_empty_ok()

define i32 @free_empty_twice() {
  %a = call ptr @malloc(i64 0)
  call void @free(ptr %a)
  call void @free(ptr %a)                         ; <- UB @free_empty_twice
  ret i32 0
}

; ASSERT UB 171: call i32 @free_empty_twice()

; Through an inttoptr pointer: the block is exposed, so the pointer may
; stand for it.
define i32 @free_empty_exposed_ok() {
  %a = call ptr @malloc(i64 0)
  %i = ptrtoint ptr %a to i64
  %q = inttoptr i64 %i to ptr
  call void @free(ptr %q)
  ret i32 1
}

; ASSERT EQ: i32 1 = call i32 @free_empty_exposed_ok()

; ptrtoaddr does not expose.
define i32 @free_empty_unexposed() {
  %a = call ptr @malloc(i64 0)
  %i = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %i to ptr
  call void @free(ptr %q)                         ; <- UB @free_empty_unexposed
  ret i32 0
}

; ASSERT UB 194: call i32 @free_empty_unexposed()

define i32 @free_empty_twice_through_inttoptr() {
  %a = call ptr @malloc(i64 0)
  %i = ptrtoint ptr %a to i64
  %q = inttoptr i64 %i to ptr
  call void @free(ptr %q)
  call void @free(ptr %q)                         ; <- UB @free_empty_twice_through_inttoptr
  ret i32 0
}

; ASSERT UB 205: call i32 @free_empty_twice_through_inttoptr()

; ---- BEGIN executable tail generated by tests/gen.py --dispatch (do not edit) ----
; `main N` runs case N alone, so UB in one case cannot mask another;
; @ub_case_N is an argument-free entry point for the same call.

; case 0 (line 25): ASSERT UB 21: call i32 @free_with_other_provenance()
define i32 @ub_case_0() {
  %r = call i32 @free_with_other_provenance()
  ret i32 %r
}

; case 1 (line 39): ASSERT UB 35: call i32 @free_with_other_block()
define i32 @ub_case_1() {
  %r = call i32 @free_with_other_block()
  ret i32 %r
}

; case 2 (line 50): ASSERT UB 46: call i32 @free_unexposed()
define i32 @ub_case_2() {
  %r = call i32 @free_unexposed()
  ret i32 %r
}

; case 3 (line 63): ASSERT EQ: i32 7 = call i32 @free_exposed_ok()
define i32 @ub_case_3() {
  %r = call i32 @free_exposed_ok()
  ret i32 %r
}

; case 4 (line 81): ASSERT UB 77: call i32 @free_fixes_the_choice()
define i32 @ub_case_4() {
  %r = call i32 @free_fixes_the_choice()
  ret i32 %r
}

; case 5 (line 98): ASSERT UB 94: call i32 @access_fixes_the_choice()
define i32 @ub_case_5() {
  %r = call i32 @access_fixes_the_choice()
  ret i32 %r
}

; case 6 (line 110): ASSERT UB 106: call i32 @free_twice_through_inttoptr()
define i32 @ub_case_6() {
  %r = call i32 @free_twice_through_inttoptr()
  ret i32 %r
}

; case 7 (line 121): ASSERT EQ: i32 1 = call i32 @free_back_at_start_ok()
define i32 @ub_case_7() {
  %r = call i32 @free_back_at_start_ok()
  ret i32 %r
}

; case 8 (line 139): ASSERT EQ: i32 1 = call i32 @empty_blocks_distinct()
define i32 @ub_case_8() {
  %r = call i32 @empty_blocks_distinct()
  ret i32 %r
}

; case 9 (line 150): ASSERT EQ: i32 1 = call i32 @block_after_empty_distinct()
define i32 @ub_case_9() {
  %r = call i32 @block_after_empty_distinct()
  ret i32 %r
}

; case 10 (line 158): ASSERT UB 154: call i32 @store_to_empty_block()
define i32 @ub_case_10() {
  %r = call i32 @store_to_empty_block()
  ret i32 %r
}

; case 11 (line 166): ASSERT EQ: i32 1 = call i32 @free_empty_ok()
define i32 @ub_case_11() {
  %r = call i32 @free_empty_ok()
  ret i32 %r
}

; case 12 (line 175): ASSERT UB 171: call i32 @free_empty_twice()
define i32 @ub_case_12() {
  %r = call i32 @free_empty_twice()
  ret i32 %r
}

; case 13 (line 187): ASSERT EQ: i32 1 = call i32 @free_empty_exposed_ok()
define i32 @ub_case_13() {
  %r = call i32 @free_empty_exposed_ok()
  ret i32 %r
}

; case 14 (line 198): ASSERT UB 194: call i32 @free_empty_unexposed()
define i32 @ub_case_14() {
  %r = call i32 @free_empty_unexposed()
  ret i32 %r
}

; case 15 (line 209): ASSERT UB 205: call i32 @free_empty_twice_through_inttoptr()
define i32 @ub_case_15() {
  %r = call i32 @free_empty_twice_through_inttoptr()
  ret i32 %r
}

@ub_fmt_start = private unnamed_addr constant [16 x i8] c"case %d: start\0A\00"
@ub_fmt_ret = private unnamed_addr constant [18 x i8] c"case %d: returned\00"
@ub_fmt_int = private unnamed_addr constant [6 x i8] c" %lld\00"
@ub_fmt_fp = private unnamed_addr constant [4 x i8] c" %g\00"
@ub_fmt_nl = private unnamed_addr constant [2 x i8] c"\0A\00"

declare i32 @printf(ptr, ...)
declare i32 @atoi(ptr)

define i32 @main(i32 %argc, ptr %argv) {
entry:
  %has_arg = icmp sge i32 %argc, 2
  br i1 %has_arg, label %dispatch, label %bad
dispatch:
  %arg1_p = getelementptr ptr, ptr %argv, i64 1
  %arg1 = load ptr, ptr %arg1_p
  %n = call i32 @atoi(ptr %arg1)
  switch i32 %n, label %bad [
    i32 0, label %case0
    i32 1, label %case1
    i32 2, label %case2
    i32 3, label %case3
    i32 4, label %case4
    i32 5, label %case5
    i32 6, label %case6
    i32 7, label %case7
    i32 8, label %case8
    i32 9, label %case9
    i32 10, label %case10
    i32 11, label %case11
    i32 12, label %case12
    i32 13, label %case13
    i32 14, label %case14
    i32 15, label %case15
  ]
case0:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 0)
  %c0_r = call i32 @ub_case_0()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 0)
  %c0_0 = sext i32 %c0_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c0_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case1:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 1)
  %c1_r = call i32 @ub_case_1()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 1)
  %c1_0 = sext i32 %c1_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c1_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case2:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 2)
  %c2_r = call i32 @ub_case_2()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 2)
  %c2_0 = sext i32 %c2_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c2_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case3:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 3)
  %c3_r = call i32 @ub_case_3()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 3)
  %c3_0 = sext i32 %c3_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c3_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case4:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 4)
  %c4_r = call i32 @ub_case_4()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 4)
  %c4_0 = sext i32 %c4_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c4_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case5:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 5)
  %c5_r = call i32 @ub_case_5()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 5)
  %c5_0 = sext i32 %c5_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c5_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case6:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 6)
  %c6_r = call i32 @ub_case_6()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 6)
  %c6_0 = sext i32 %c6_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c6_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case7:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 7)
  %c7_r = call i32 @ub_case_7()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 7)
  %c7_0 = sext i32 %c7_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c7_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case8:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 8)
  %c8_r = call i32 @ub_case_8()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 8)
  %c8_0 = sext i32 %c8_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c8_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case9:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 9)
  %c9_r = call i32 @ub_case_9()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 9)
  %c9_0 = sext i32 %c9_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c9_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case10:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 10)
  %c10_r = call i32 @ub_case_10()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 10)
  %c10_0 = sext i32 %c10_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c10_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case11:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 11)
  %c11_r = call i32 @ub_case_11()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 11)
  %c11_0 = sext i32 %c11_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c11_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case12:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 12)
  %c12_r = call i32 @ub_case_12()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 12)
  %c12_0 = sext i32 %c12_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c12_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case13:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 13)
  %c13_r = call i32 @ub_case_13()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 13)
  %c13_0 = sext i32 %c13_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c13_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case14:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 14)
  %c14_r = call i32 @ub_case_14()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 14)
  %c14_0 = sext i32 %c14_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c14_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case15:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 15)
  %c15_r = call i32 @ub_case_15()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 15)
  %c15_0 = sext i32 %c15_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c15_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
bad:
  ret i32 2
}
; ---- END executable tail ----
