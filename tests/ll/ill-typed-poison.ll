; An operation first tests the type of its operands, before it looks at
; them.  At a type it does not apply to it fails on numbers and on poison
; alike; before, a poison operand gave poison.  None of this is valid IR.

define i32 @add_ptr_values(ptr %p) {
  %x = add ptr %p, %p
  ret i32 0
}

define i32 @add_ptr_poison(ptr %p) {
  %x = add ptr poison, %p
  ret i32 0
}

define i32 @add_double_poison() {
  %x = add double poison, 1.0
  ret i32 0
}

define i32 @fadd_i32_values() {
  %x = fadd i32 1, 2
  ret i32 0
}

define i32 @fadd_i32_poison() {
  %x = fadd i32 poison, 2
  ret i32 0
}

define i32 @fneg_i32_poison() {
  %x = fneg i32 poison
  ret i32 0
}

define i32 @fcmp_i32_poison() {
  %x = fcmp oeq i32 poison, poison
  ret i32 0
}

define i32 @icmp_double_values() {
  %x = icmp eq double 1.0, 2.0
  ret i32 0
}

define i32 @icmp_double_poison() {
  %x = icmp eq double poison, 2.0
  ret i32 0
}

; at the types they apply to, the operations stay strict in poison
define i32 @add_i32_poison() {
  %x = add i32 poison, 1
  ret i32 0
}

define i32 @fadd_double_poison() {
  %x = fadd double poison, 1.0
  ret i32 0
}

define i32 @fneg_float_poison() {
  %x = fneg float poison
  ret i32 0
}

define i32 @fcmp_double_poison() {
  %x = fcmp oeq double poison, 1.0
  ret i32 0
}

define i32 @icmp_ptr_poison(ptr %p) {
  %x = icmp eq ptr poison, %p
  ret i32 0
}

define i32 @icmp_vector_poison() {
  %x = icmp slt <2 x i32> poison, <i32 1, i32 2>
  ret i32 0
}

; ASSERT FAILS: call i32 @add_ptr_values(ptr null)
; ASSERT FAILS: call i32 @add_ptr_poison(ptr null)
; ASSERT FAILS: call i32 @add_double_poison()
; ASSERT FAILS: call i32 @fadd_i32_values()
; ASSERT FAILS: call i32 @fadd_i32_poison()
; ASSERT FAILS: call i32 @fneg_i32_poison()
; ASSERT FAILS: call i32 @fcmp_i32_poison()
; ASSERT FAILS: call i32 @icmp_double_values()
; ASSERT FAILS: call i32 @icmp_double_poison()
; ASSERT EQ: i32 0 = call i32 @add_i32_poison()
; ASSERT EQ: i32 0 = call i32 @fadd_double_poison()
; ASSERT EQ: i32 0 = call i32 @fneg_float_poison()
; ASSERT EQ: i32 0 = call i32 @fcmp_double_poison()
; ASSERT EQ: i32 0 = call i32 @icmp_ptr_poison(ptr null)
; ASSERT EQ: i32 0 = call i32 @icmp_vector_poison()
