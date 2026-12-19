; A read at a type with a base type that is not supported (half, fp128,
; ...) fails whatever the bytes.  Before, an aggregate with such a field
; read as poison from uninitialized bytes and failed on others; and a
; byte of any value refines an uninitialized one.  These are valid IR.
;
; ptrtoint and ptrtoaddr test their types first, as inttoptr does: from a
; type that is not a pointer they fail for a poison operand too.  An
; ill-typed inttoptr fails likewise; both were undefined behaviour.
; That is not valid IR.

define i32 @load_half_struct_uninit() {
  %p = alloca {half, i32}
  %v = load {half, i32}, ptr %p
  ret i32 0
}

define i32 @load_half_struct_init() {
  %p = alloca {half, i32}
  store i64 0, ptr %p
  %v = load {half, i32}, ptr %p
  ret i32 0
}

define i32 @load_half_array_uninit() {
  %p = alloca [2 x half]
  %v = load [2 x half], ptr %p
  ret i32 0
}

define i32 @load_half_array_init() {
  %p = alloca [2 x half]
  store i32 0, ptr %p, align 2
  %v = load [2 x half], ptr %p
  ret i32 0
}

define i32 @load_fp128_nested_uninit() {
  %p = alloca {i32, [2 x {fp128}]}
  %v = load {i32, [2 x {fp128}]}, ptr %p
  ret i32 0
}

define i32 @load_half_uninit() {
  %p = alloca half
  %v = load half, ptr %p
  ret i32 0
}

define i32 @bitcast_vec_half_poison() {
  %v = bitcast <2 x i16> poison to <2 x half>
  ret i32 0
}

define i32 @bitcast_vec_half_value() {
  %v = bitcast <2 x i16> <i16 1, i16 2> to <2 x half>
  ret i32 0
}

define i32 @ptrtoint_nonptr_poison() {
  %v = ptrtoint i32 poison to i64
  ret i32 0
}

define i32 @ptrtoint_nonptr_value() {
  %v = ptrtoint i32 5 to i64
  ret i32 0
}

define i32 @inttoptr_nonint_poison() {
  %v = inttoptr float poison to ptr
  ret i32 0
}

define i32 @inttoptr_nonint_value() {
  %v = inttoptr float 1.0 to ptr
  ret i32 0
}

; what is supported still returns

define i32 @load_float_struct_uninit() {
  %p = alloca {float, i32}
  %v = load {float, i32}, ptr %p
  ret i32 0
}

define i32 @ptrtoint_poison() {
  %v = ptrtoint ptr poison to i64
  ret i32 0
}

define i32 @ptrtoint_value(ptr %p) {
  %v = ptrtoint ptr %p to i64
  ret i32 0
}

; ASSERT FAILS: call i32 @load_half_struct_uninit()
; ASSERT FAILS: call i32 @load_half_struct_init()
; ASSERT FAILS: call i32 @load_half_array_uninit()
; ASSERT FAILS: call i32 @load_half_array_init()
; ASSERT FAILS: call i32 @load_fp128_nested_uninit()
; ASSERT FAILS: call i32 @load_half_uninit()
; ASSERT FAILS: call i32 @bitcast_vec_half_poison()
; ASSERT FAILS: call i32 @bitcast_vec_half_value()
; ASSERT FAILS: call i32 @ptrtoint_nonptr_poison()
; ASSERT FAILS: call i32 @ptrtoint_nonptr_value()
; ASSERT FAILS: call i32 @inttoptr_nonint_poison()
; ASSERT FAILS: call i32 @inttoptr_nonint_value()
; ASSERT EQ: i32 0 = call i32 @load_float_struct_uninit()
; ASSERT EQ: i32 0 = call i32 @ptrtoint_poison()
; ASSERT EQ: i32 0 = call i32 @ptrtoint_value(ptr null)
