; The memory intrinsics test the types they are called at before they look
; at an argument, like the others (intrinsic-sig.ll).  Before, llvm.memcpy
; with a poison destination at i32 and length 0 returned and failed on a
; number in its place, and so did llvm.memset with a poison fill value at
; i32.  At their types a length of zero is a no-op whatever the pointers.
;
; A lifetime marker on the literal poison does nothing.  On a value that
; is poison when the call is made it fails: the argument is not the result
; of an alloca.  Before, it did nothing there, and with a pointer in the
; place of the poison it reset the object.  The calls that fail are not
; valid IR.

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.lifetime.end.p0(ptr)

define i32 @memcpy_type_poison() {
  %q = alloca i32
  call void @llvm.memcpy.p0.p0.i64(i32 poison, ptr %q, i64 0, i1 false)
  ret i32 0
}

define i32 @memcpy_type_number() {
  %q = alloca i32
  call void @llvm.memcpy.p0.p0.i64(i32 5, ptr %q, i64 0, i1 false)
  ret i32 0
}

define i32 @memcpy_zero_poison() {
  %q = alloca i32
  call void @llvm.memcpy.p0.p0.i64(ptr poison, ptr %q, i64 0, i1 false)
  ret i32 0
}

define i32 @memcpy_zero_pointer() {
  %q = alloca i32
  %p = alloca i32
  call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %q, i64 0, i1 false)
  ret i32 0
}

define i32 @memset_type_poison() {
  %q = alloca i32
  call void @llvm.memset.p0.i64(ptr %q, i32 poison, i64 4, i1 false)
  ret i32 0
}

define i32 @memset_type_number() {
  %q = alloca i32
  call void @llvm.memset.p0.i64(ptr %q, i32 7, i64 4, i1 false)
  ret i32 0
}

define i32 @memset_zero_poison() {
  call void @llvm.memset.p0.i64(ptr poison, i8 1, i64 0, i1 false)
  ret i32 0
}

define i32 @marker_literal() {
  %q = alloca i32
  store i32 3, ptr %q
  call void @llvm.lifetime.end.p0(ptr poison)
  %v = load i32, ptr %q
  ret i32 %v
}

define i32 @marker_computed_poison() {
  %q = alloca i32
  store i32 3, ptr %q
  %p = getelementptr i32, ptr %q, i32 poison
  call void @llvm.lifetime.end.p0(ptr %p)
  %v = load i32, ptr %q
  ret i32 %v
}

define i32 @marker_type_poison() {
  call void @llvm.lifetime.end.p0(i32 poison, i32 poison)
  ret i32 0
}

define i32 @marker_type_number() {
  call void @llvm.lifetime.end.p0(i32 poison, i32 5)
  ret i32 0
}

; ASSERT FAILS: call i32 @memcpy_type_poison()
; ASSERT FAILS: call i32 @memcpy_type_number()
; ASSERT EQ: i32 0 = call i32 @memcpy_zero_poison()
; ASSERT EQ: i32 0 = call i32 @memcpy_zero_pointer()
; ASSERT FAILS: call i32 @memset_type_poison()
; ASSERT FAILS: call i32 @memset_type_number()
; ASSERT EQ: i32 0 = call i32 @memset_zero_poison()
; ASSERT EQ: i32 3 = call i32 @marker_literal()
; ASSERT FAILS: call i32 @marker_computed_poison()
; ASSERT FAILS: call i32 @marker_type_poison()
; ASSERT FAILS: call i32 @marker_type_number()
