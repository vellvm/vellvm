; An intrinsic first tests the types it is called at, before it looks at
; an argument.  At types it is not defined at it fails on numbers and on
; poison alike; before, the integer intrinsics gave poison for a poison
; argument and failed on a number in its place.  At its types a poison
; argument makes the result poison, for llvm.fabs, llvm.maxnum and
; llvm.minimum too, which used to fail there.  The calls that fail are not
; valid IR, except the ones on vectors, which are not implemented.

declare i32 @llvm.smax.i32(i32, i32)
declare <2 x i32> @llvm.smax.v2i32(<2 x i32>, <2 x i32>)
declare i64 @llvm.smax.i64(i32, i32)
declare i32 @llvm.umin.i32(i64, i32)
declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32)
declare i32 @llvm.ctlz.i32(i32, i1)
declare i32 @llvm.vector.reduce.add.v2i32(<2 x i32>)
declare float @llvm.fabs.f32(float)
declare i32 @llvm.fabs.i32(i32)
declare double @llvm.maxnum.f64(double, double)
declare double @llvm.minimum.f64(double, double)

define i32 @smax_numbers() {
  %r = call i32 @llvm.smax.i32(i32 5, i32 7)
  ret i32 %r
}

define i32 @smax_poison() {
  %r = call i32 @llvm.smax.i32(i32 poison, i32 7)
  ret i32 0
}

define i32 @smax_vector_numbers() {
  %r = call <2 x i32> @llvm.smax.v2i32(<2 x i32> <i32 5, i32 1>, <2 x i32> <i32 1, i32 1>)
  ret i32 0
}

define i32 @smax_vector_poison() {
  %r = call <2 x i32> @llvm.smax.v2i32(<2 x i32> <i32 poison, i32 1>, <2 x i32> <i32 1, i32 1>)
  ret i32 0
}

define i32 @smax_result_numbers() {
  %r = call i64 @llvm.smax.i64(i32 5, i32 1)
  ret i32 0
}

define i32 @smax_result_poison() {
  %r = call i64 @llvm.smax.i64(i32 poison, i32 1)
  ret i32 0
}

define i32 @umin_widths_numbers() {
  %r = call i32 @llvm.umin.i32(i64 5, i32 1)
  ret i32 0
}

define i32 @umin_widths_poison() {
  %r = call i32 @llvm.umin.i32(i64 poison, i32 1)
  ret i32 0
}

define i32 @overflow_poison() {
  %r = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 poison, i32 1)
  ret i32 0
}

define i32 @ctlz_poison() {
  %r = call i32 @llvm.ctlz.i32(i32 poison, i1 false)
  ret i32 0
}

define i32 @reduce_numbers() {
  %r = call i32 @llvm.vector.reduce.add.v2i32(<2 x i32> <i32 5, i32 1>)
  ret i32 %r
}

define i32 @reduce_poison_lane() {
  %r = call i32 @llvm.vector.reduce.add.v2i32(<2 x i32> <i32 poison, i32 1>)
  ret i32 0
}

define i32 @fabs_poison() {
  %r = call float @llvm.fabs.f32(float poison)
  ret i32 0
}

define float @fabs_number() {
  %r = call float @llvm.fabs.f32(float -2.0)
  ret float %r
}

define i32 @fabs_i32_number() {
  %r = call i32 @llvm.fabs.i32(i32 5)
  ret i32 0
}

define i32 @fabs_i32_poison() {
  %r = call i32 @llvm.fabs.i32(i32 poison)
  ret i32 0
}

define i32 @maxnum_poison() {
  %r = call double @llvm.maxnum.f64(double poison, double 1.0)
  ret i32 0
}

define i32 @minimum_poison() {
  %r = call double @llvm.minimum.f64(double 1.0, double poison)
  ret i32 0
}

; ASSERT EQ: i32 7 = call i32 @smax_numbers()
; ASSERT EQ: i32 0 = call i32 @smax_poison()
; ASSERT FAILS: call i32 @smax_vector_numbers()
; ASSERT FAILS: call i32 @smax_vector_poison()
; ASSERT FAILS: call i32 @smax_result_numbers()
; ASSERT FAILS: call i32 @smax_result_poison()
; ASSERT FAILS: call i32 @umin_widths_numbers()
; ASSERT FAILS: call i32 @umin_widths_poison()
; ASSERT EQ: i32 0 = call i32 @overflow_poison()
; ASSERT EQ: i32 0 = call i32 @ctlz_poison()
; ASSERT EQ: i32 6 = call i32 @reduce_numbers()
; ASSERT EQ: i32 0 = call i32 @reduce_poison_lane()
; ASSERT EQ: i32 0 = call i32 @fabs_poison()
; ASSERT EQ: float 2.0 = call float @fabs_number()
; ASSERT FAILS: call i32 @fabs_i32_number()
; ASSERT FAILS: call i32 @fabs_i32_poison()
; ASSERT EQ: i32 0 = call i32 @maxnum_poison()
; ASSERT EQ: i32 0 = call i32 @minimum_poison()
