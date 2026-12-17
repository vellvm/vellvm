; The provenance of pointers made by inttoptr: cases from the provenance RFC
; (https://hackmd.io/@nikic/SJBt4mFCll).
;
; "inttoptr picks a provenance from the previously exposed set ... The choice
; is angelic: one that makes execution well defined; if none exists, UB.  The
; choice is fixed once the pointer is used in a provenance-restricted
; operation."
;
; In Vellvm the provenance of such a pointer is a variable, for one of the
; objects exposed when the inttoptr runs, or for none.  The executable
; semantics keeps the objects it can still stand for; an access decides.
; See also provenance-expose.ll (what exposes) and provenance.ll.

declare ptr @malloc(i64)
declare void @free(ptr)

@gc = constant i32 3
@slot = global ptr null

; ---------------------------------------------------------------------------
; Which object: decided by the access, not by the address of the inttoptr
; ---------------------------------------------------------------------------

; One past the end of %p is not an address of %p's bytes, and may be the
; address of another object.  The pointer made of it can still stand for
; %p: moved back, it accesses %p.
define i32 @one_past_the_end_ok() {
  %p = alloca i32
  store i32 11, ptr %p
  %pi = ptrtoint ptr %p to i64
  %ei = add i64 %pi, 4
  %e = inttoptr i64 %ei to ptr
  %b = getelementptr i8, ptr %e, i64 -4
  %v = load i32, ptr %b
  ret i32 %v
}

; ASSERT EQ: i32 11 = call i32 @one_past_the_end_ok()

; inttoptr (ptrtoint %p) is not %p: with %q exposed too, it can stand for
; %q.  (The fold of inttoptr (ptrtoint p) to p is not a refinement:
; compare @cross_object_gep in provenance.ll, where the same access through
; a gep of %p is UB.)
define i32 @roundtrip_reaches_other_object_ok() {
  %p = alloca i32
  %q = alloca i32
  store i32 5, ptr %q
  %pi = ptrtoint ptr %p to i64
  %qi = ptrtoint ptr %q to i64
  %r = inttoptr i64 %pi to ptr
  %d = sub i64 %qi, %pi
  %g = getelementptr i8, ptr %r, i64 %d
  %v = load i32, ptr %g
  ret i32 %v
}

; ASSERT EQ: i32 5 = call i32 @roundtrip_reaches_other_object_ok()

; ---------------------------------------------------------------------------
; One pointer, one object
; ---------------------------------------------------------------------------

; The choice is one object.  After the access to %p, the pointer stands for
; %p, and what is derived from it cannot access %q, exposed or not.
define i32 @one_pointer_two_objects() {
  %p = alloca i32
  %q = alloca i32
  store i32 1, ptr %p
  store i32 2, ptr %q
  %pi = ptrtoint ptr %p to i64
  %qi = ptrtoint ptr %q to i64
  %r = inttoptr i64 %pi to ptr
  %a = load i32, ptr %r
  %d = sub i64 %qi, %pi
  %g = getelementptr i8, ptr %r, i64 %d
  %b = load i32, ptr %g                           ; <- UB @one_pointer_two_objects
  %s = add i32 %a, %b
  ret i32 %s
}

; ASSERT UB 76: call i32 @one_pointer_two_objects()

; The same when the first access is a store.
define i32 @one_pointer_two_objects_store() {
  %p = alloca i32
  %q = alloca i32
  store i32 2, ptr %q
  %pi = ptrtoint ptr %p to i64
  %qi = ptrtoint ptr %q to i64
  %r = inttoptr i64 %pi to ptr
  store i32 1, ptr %r
  %d = sub i64 %qi, %pi
  %g = getelementptr i8, ptr %r, i64 %d
  store i32 3, ptr %g                             ; <- UB @one_pointer_two_objects_store
  ret i32 0
}

; ASSERT UB 94: call i32 @one_pointer_two_objects_store()

; Two inttoptr of the same integer are two choices.  (So they cannot be
; merged into one: that would turn this program into the one above.)
define i32 @two_inttoptr_two_objects_ok() {
  %p = alloca i32
  %q = alloca i32
  store i32 1, ptr %p
  store i32 2, ptr %q
  %pi = ptrtoint ptr %p to i64
  %qi = ptrtoint ptr %q to i64
  %r1 = inttoptr i64 %pi to ptr
  %a = load i32, ptr %r1
  %r2 = inttoptr i64 %pi to ptr
  %d = sub i64 %qi, %pi
  %g = getelementptr i8, ptr %r2, i64 %d
  %b = load i32, ptr %g
  %s = add i32 %a, %b
  ret i32 %s
}

; ASSERT EQ: i32 3 = call i32 @two_inttoptr_two_objects_ok()

; The choice goes with the pointer through memory.
define i32 @choice_through_memory() {
  %p = alloca i32
  %q = alloca i32
  store i32 1, ptr %p
  store i32 2, ptr %q
  %pi = ptrtoint ptr %p to i64
  %qi = ptrtoint ptr %q to i64
  %r = inttoptr i64 %pi to ptr
  store ptr %r, ptr @slot
  %a = load i32, ptr %r
  %r2 = load ptr, ptr @slot
  %d = sub i64 %qi, %pi
  %g = getelementptr i8, ptr %r2, i64 %d
  %b = load i32, ptr %g                           ; <- UB @choice_through_memory
  ret i32 %b
}

; ASSERT UB 135: call i32 @choice_through_memory()

; ---------------------------------------------------------------------------
; Exposed when the inttoptr runs
; ---------------------------------------------------------------------------

; An object exposed after the inttoptr is not one it can stand for.  (So an
; inttoptr cannot be moved before a ptrtoint.)
define i32 @inttoptr_before_ptrtoint() {
  %p = alloca i32
  store i32 5, ptr %p
  %pa = ptrtoaddr ptr %p to i64
  %r = inttoptr i64 %pa to ptr
  %pi = ptrtoint ptr %p to i64
  %v = load i32, ptr %r                           ; <- UB @inttoptr_before_ptrtoint
  ret i32 %v
}

; ASSERT UB 153: call i32 @inttoptr_before_ptrtoint()

; A ptrtoint whose result is not used still exposes.  (So it cannot be
; deleted.)
define i32 @unused_ptrtoint_exposes_ok() {
  %p = alloca i32
  store i32 5, ptr %p
  %unused = ptrtoint ptr %p to i64
  %pa = ptrtoaddr ptr %p to i64
  %r = inttoptr i64 %pa to ptr
  %v = load i32, ptr %r
  ret i32 %v
}

; ASSERT EQ: i32 5 = call i32 @unused_ptrtoint_exposes_ok()

; ptrtoint of a pointer derived from %p exposes %p.
define i32 @expose_through_gep_ok() {
  %p = alloca i32
  store i32 6, ptr %p
  %g = getelementptr i8, ptr %p, i64 2
  %gi = ptrtoint ptr %g to i64
  %pi = sub i64 %gi, 2
  %r = inttoptr i64 %pi to ptr
  %v = load i32, ptr %r
  ret i32 %v
}

; ASSERT EQ: i32 6 = call i32 @expose_through_gep_ok()

; ptrtoint of a pointer made by inttoptr is its address.  (ptrtoint
; (inttoptr i) folds to i.)
define i64 @ptrtoint_of_inttoptr() {
  %r = inttoptr i64 12345 to ptr
  %i = ptrtoint ptr %r to i64
  ret i64 %i
}

; ASSERT EQ: i64 12345 = call i64 @ptrtoint_of_inttoptr()

; ptrtoint of a pointer made by inttoptr exposes nothing new: the pointer
; has no object of its own.
define i32 @ptrtoint_of_inttoptr_exposes_nothing() {
  %q = alloca i32
  store i32 5, ptr %q
  %qa = ptrtoaddr ptr %q to i64
  %r = inttoptr i64 %qa to ptr
  %ri = ptrtoint ptr %r to i64
  %r2 = inttoptr i64 %ri to ptr
  %v = load i32, ptr %r2                          ; <- UB @ptrtoint_of_inttoptr_exposes_nothing
  ret i32 %v
}

; ASSERT UB 206: call i32 @ptrtoint_of_inttoptr_exposes_nothing()

; ---------------------------------------------------------------------------
; Objects that are gone
; ---------------------------------------------------------------------------

; A freed object is not exposed any more.
define i32 @freed_then_inttoptr() {
  %p = call ptr @malloc(i64 4)
  store i32 5, ptr %p
  %pi = ptrtoint ptr %p to i64
  call void @free(ptr %p)
  %r = inttoptr i64 %pi to ptr
  %v = load i32, ptr %r                           ; <- UB @freed_then_inttoptr
  ret i32 %v
}

; ASSERT UB 223: call i32 @freed_then_inttoptr()

; Nor does a pointer made before the free reach a new object at the same
; address.
define i32 @inttoptr_then_freed() {
  %p = call ptr @malloc(i64 4)
  %pi = ptrtoint ptr %p to i64
  %r = inttoptr i64 %pi to ptr
  call void @free(ptr %p)
  %q = call ptr @malloc(i64 4)
  store i32 3, ptr %q
  %v = load i32, ptr %r                           ; <- UB @inttoptr_then_freed
  ret i32 %v
}

; ASSERT UB 238: call i32 @inttoptr_then_freed()

; The object of a frame that has returned.
define i64 @expose_local() {
  %p = alloca i32
  store i32 5, ptr %p
  %pi = ptrtoint ptr %p to i64
  ret i64 %pi
}

define i32 @dead_frame() {
  %pi = call i64 @expose_local()
  %r = inttoptr i64 %pi to ptr
  %v = load i32, ptr %r                           ; <- UB @dead_frame
  ret i32 %v
}

; ASSERT UB 255: call i32 @dead_frame()

; ---------------------------------------------------------------------------
; The pointer is as good as the object's own
; ---------------------------------------------------------------------------

; A heap object, written through the pointer of inttoptr and freed through
; it.
define i32 @heap_roundtrip_ok() {
  %p = call ptr @malloc(i64 8)
  %pi = ptrtoint ptr %p to i64
  %r = inttoptr i64 %pi to ptr
  store i32 4, ptr %r
  %g = getelementptr i32, ptr %r, i64 1
  store i32 5, ptr %g
  %a = load i32, ptr %p
  %h = getelementptr i32, ptr %p, i64 1
  %b = load i32, ptr %h
  call void @free(ptr %r)
  %s = add i32 %a, %b
  ret i32 %s
}

; ASSERT EQ: i32 9 = call i32 @heap_roundtrip_ok()

; A constant stays constant.
define i32 @store_to_constant() {
  %gi = ptrtoint ptr @gc to i64
  %r = inttoptr i64 %gi to ptr
  store i32 4, ptr %r                             ; <- UB @store_to_constant
  ret i32 0
}

; ASSERT UB 288: call i32 @store_to_constant()

; Out of the bounds of the object it stands for.
define i32 @out_of_bounds() {
  %p = alloca i32
  store i32 5, ptr %p
  %pi = ptrtoint ptr %p to i64
  %r = inttoptr i64 %pi to ptr
  %a = load i32, ptr %r
  %g = getelementptr i8, ptr %r, i64 1024
  %v = load i32, ptr %g                           ; <- UB @out_of_bounds
  ret i32 %v
}

; ASSERT UB 302: call i32 @out_of_bounds()

; Through a phi: the pointer of inttoptr on one path, the object's own on
; the other.
define i32 @through_phi_ok(i1 %c) {
entry:
  %p = alloca i32
  store i32 8, ptr %p
  %pi = ptrtoint ptr %p to i64
  br i1 %c, label %a, label %b
a:
  %r = inttoptr i64 %pi to ptr
  br label %join
b:
  br label %join
join:
  %x = phi ptr [ %r, %a ], [ %p, %b ]
  %v = load i32, ptr %x
  ret i32 %v
}

; ASSERT EQ: i32 8 = call i32 @through_phi_ok(i1 1)
; ASSERT EQ: i32 8 = call i32 @through_phi_ok(i1 0)

; ---------------------------------------------------------------------------
; A pointer put together from the bytes of two
; ---------------------------------------------------------------------------

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)

; Two casts of one address are two choices.  A pointer made of bytes of
; both has the provenance of both: it stands for an object that both can
; stand for.  Here that is %x.
define i32 @mixed_casts_same_object_ok() {
  %x = alloca i32
  store i32 7, ptr %x
  %xi = ptrtoint ptr %x to i64
  %p = inttoptr i64 %xi to ptr
  %q = inttoptr i64 %xi to ptr
  %s1 = alloca ptr
  %s2 = alloca ptr
  %d = alloca ptr
  store ptr %p, ptr %s1
  store ptr %q, ptr %s2
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s1, i64 4, i1 false)
  %d4 = getelementptr i8, ptr %d, i64 4
  %s24 = getelementptr i8, ptr %s2, i64 4
  call void @llvm.memcpy.p0.p0.i64(ptr %d4, ptr %s24, i64 4, i1 false)
  %r = load ptr, ptr %d
  %v = load i32, ptr %r
  ret i32 %v
}

; ASSERT EQ: i32 7 = call i32 @mixed_casts_same_object_ok()

; The access through the mixed pointer decides for both casts: %q stands
; for %x from then on, and cannot reach %y.  (Without that access it
; could: @roundtrip_reaches_other_object_ok.)
define i32 @mixed_casts_bind_both() {
  %x = alloca i32
  %y = alloca i32
  store i32 7, ptr %x
  store i32 8, ptr %y
  %xi = ptrtoint ptr %x to i64
  %yi = ptrtoint ptr %y to i64
  %p = inttoptr i64 %xi to ptr
  %q = inttoptr i64 %xi to ptr
  %s1 = alloca ptr
  %s2 = alloca ptr
  %d = alloca ptr
  store ptr %p, ptr %s1
  store ptr %q, ptr %s2
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s1, i64 4, i1 false)
  %d4 = getelementptr i8, ptr %d, i64 4
  %s24 = getelementptr i8, ptr %s2, i64 4
  call void @llvm.memcpy.p0.p0.i64(ptr %d4, ptr %s24, i64 4, i1 false)
  %r = load ptr, ptr %d
  %v = load i32, ptr %r
  %dd = sub i64 %yi, %xi
  %g = getelementptr i8, ptr %q, i64 %dd
  %w = load i32, ptr %g                  ; <- UB @mixed_casts_bind_both
  ret i32 %w
}

; ASSERT UB 386: call i32 @mixed_casts_bind_both()

; Bytes of %x itself and of a cast that cannot stand for %x (nothing was
; exposed when it was made: ptrtoaddr does not expose) make a pointer that
; can access nothing, though %x alone could.
define i32 @mixed_with_unexposed_cast() {
  %x = alloca i32
  store i32 7, ptr %x
  %xa = ptrtoaddr ptr %x to i64
  %q = inttoptr i64 %xa to ptr
  %s1 = alloca ptr
  %s2 = alloca ptr
  %d = alloca ptr
  store ptr %x, ptr %s1
  store ptr %q, ptr %s2
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s1, i64 4, i1 false)
  %d4 = getelementptr i8, ptr %d, i64 4
  %s24 = getelementptr i8, ptr %s2, i64 4
  call void @llvm.memcpy.p0.p0.i64(ptr %d4, ptr %s24, i64 4, i1 false)
  %r = load ptr, ptr %d
  %v = load i32, ptr %r                  ; <- UB @mixed_with_unexposed_cast
  ret i32 %v
}

; ASSERT UB 410: call i32 @mixed_with_unexposed_cast()

; ---- BEGIN executable tail generated by tests/gen.py --dispatch (do not edit) ----
; `main N` runs case N alone, so UB in one case cannot mask another;
; @ub_case_N is an argument-free entry point for the same call.

; case 0 (line 38): ASSERT EQ: i32 11 = call i32 @one_past_the_end_ok()
define i32 @ub_case_0() {
  %r = call i32 @one_past_the_end_ok()
  ret i32 %r
}

; case 1 (line 57): ASSERT EQ: i32 5 = call i32 @roundtrip_reaches_other_object_ok()
define i32 @ub_case_1() {
  %r = call i32 @roundtrip_reaches_other_object_ok()
  ret i32 %r
}

; case 2 (line 81): ASSERT UB 76: call i32 @one_pointer_two_objects()
define i32 @ub_case_2() {
  %r = call i32 @one_pointer_two_objects()
  ret i32 %r
}

; case 3 (line 98): ASSERT UB 94: call i32 @one_pointer_two_objects_store()
define i32 @ub_case_3() {
  %r = call i32 @one_pointer_two_objects_store()
  ret i32 %r
}

; case 4 (line 119): ASSERT EQ: i32 3 = call i32 @two_inttoptr_two_objects_ok()
define i32 @ub_case_4() {
  %r = call i32 @two_inttoptr_two_objects_ok()
  ret i32 %r
}

; case 5 (line 139): ASSERT UB 135: call i32 @choice_through_memory()
define i32 @ub_case_5() {
  %r = call i32 @choice_through_memory()
  ret i32 %r
}

; case 6 (line 157): ASSERT UB 153: call i32 @inttoptr_before_ptrtoint()
define i32 @ub_case_6() {
  %r = call i32 @inttoptr_before_ptrtoint()
  ret i32 %r
}

; case 7 (line 171): ASSERT EQ: i32 5 = call i32 @unused_ptrtoint_exposes_ok()
define i32 @ub_case_7() {
  %r = call i32 @unused_ptrtoint_exposes_ok()
  ret i32 %r
}

; case 8 (line 185): ASSERT EQ: i32 6 = call i32 @expose_through_gep_ok()
define i32 @ub_case_8() {
  %r = call i32 @expose_through_gep_ok()
  ret i32 %r
}

; case 9 (line 195): ASSERT EQ: i64 12345 = call i64 @ptrtoint_of_inttoptr()
define i64 @ub_case_9() {
  %r = call i64 @ptrtoint_of_inttoptr()
  ret i64 %r
}

; case 10 (line 210): ASSERT UB 206: call i32 @ptrtoint_of_inttoptr_exposes_nothing()
define i32 @ub_case_10() {
  %r = call i32 @ptrtoint_of_inttoptr_exposes_nothing()
  ret i32 %r
}

; case 11 (line 227): ASSERT UB 223: call i32 @freed_then_inttoptr()
define i32 @ub_case_11() {
  %r = call i32 @freed_then_inttoptr()
  ret i32 %r
}

; case 12 (line 242): ASSERT UB 238: call i32 @inttoptr_then_freed()
define i32 @ub_case_12() {
  %r = call i32 @inttoptr_then_freed()
  ret i32 %r
}

; case 13 (line 259): ASSERT UB 255: call i32 @dead_frame()
define i32 @ub_case_13() {
  %r = call i32 @dead_frame()
  ret i32 %r
}

; case 14 (line 282): ASSERT EQ: i32 9 = call i32 @heap_roundtrip_ok()
define i32 @ub_case_14() {
  %r = call i32 @heap_roundtrip_ok()
  ret i32 %r
}

; case 15 (line 292): ASSERT UB 288: call i32 @store_to_constant()
define i32 @ub_case_15() {
  %r = call i32 @store_to_constant()
  ret i32 %r
}

; case 16 (line 306): ASSERT UB 302: call i32 @out_of_bounds()
define i32 @ub_case_16() {
  %r = call i32 @out_of_bounds()
  ret i32 %r
}

; case 17 (line 327): ASSERT EQ: i32 8 = call i32 @through_phi_ok(i1 1)
define i32 @ub_case_17() {
  %r = call i32 @through_phi_ok(i1 1)
  ret i32 %r
}

; case 18 (line 328): ASSERT EQ: i32 8 = call i32 @through_phi_ok(i1 0)
define i32 @ub_case_18() {
  %r = call i32 @through_phi_ok(i1 0)
  ret i32 %r
}

; case 19 (line 359): ASSERT EQ: i32 7 = call i32 @mixed_casts_same_object_ok()
define i32 @ub_case_19() {
  %r = call i32 @mixed_casts_same_object_ok()
  ret i32 %r
}

; case 20 (line 390): ASSERT UB 386: call i32 @mixed_casts_bind_both()
define i32 @ub_case_20() {
  %r = call i32 @mixed_casts_bind_both()
  ret i32 %r
}

; case 21 (line 414): ASSERT UB 410: call i32 @mixed_with_unexposed_cast()
define i32 @ub_case_21() {
  %r = call i32 @mixed_with_unexposed_cast()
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
    i32 16, label %case16
    i32 17, label %case17
    i32 18, label %case18
    i32 19, label %case19
    i32 20, label %case20
    i32 21, label %case21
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
  %c9_r = call i64 @ub_case_9()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 9)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c9_r)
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
case16:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 16)
  %c16_r = call i32 @ub_case_16()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 16)
  %c16_0 = sext i32 %c16_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c16_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case17:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 17)
  %c17_r = call i32 @ub_case_17()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 17)
  %c17_0 = sext i32 %c17_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c17_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case18:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 18)
  %c18_r = call i32 @ub_case_18()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 18)
  %c18_0 = sext i32 %c18_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c18_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case19:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 19)
  %c19_r = call i32 @ub_case_19()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 19)
  %c19_0 = sext i32 %c19_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c19_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case20:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 20)
  %c20_r = call i32 @ub_case_20()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 20)
  %c20_0 = sext i32 %c20_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c20_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
case21:
  call i32 (ptr, ...) @printf(ptr @ub_fmt_start, i32 21)
  %c21_r = call i32 @ub_case_21()
  call i32 (ptr, ...) @printf(ptr @ub_fmt_ret, i32 21)
  %c21_0 = sext i32 %c21_r to i64
  call i32 (ptr, ...) @printf(ptr @ub_fmt_int, i64 %c21_0)
  call i32 (ptr, ...) @printf(ptr @ub_fmt_nl)
  ret i32 0
bad:
  ret i32 2
}
; ---- END executable tail ----
