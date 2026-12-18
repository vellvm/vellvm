; An operation that Vellvm does not support fails on every operand, a
; poison one included.  If it gave poison there, a value that refines the
; poison would fail where the poison did not, and a failure of the target
; is not a refinement.  Each function below failed on numbers already;
; its twin with a poison operand used to return.

; frem is not implemented.
define i32 @frem_numbers() {
  %x = frem double 5.0, 3.0
  ret i32 0
}

define i32 @frem_poison() {
  %x = frem double poison, 3.0
  ret i32 0
}

define i32 @frem_float_poison() {
  %x = frem float 5.0, poison
  ret i32 0
}

define i32 @frem_vector_poison() {
  %x = frem <2 x double> poison, <double 3.0, double 3.0>
  ret i32 0
}

; iptr has no sign in the infinite model: no sdiv, srem, ashr, and no
; signed comparison.
define i32 @ashr_iptr_numbers() {
  %x = ashr iptr 8, 1
  ret i32 0
}

define i32 @ashr_iptr_poison() {
  %x = ashr iptr poison, 1
  ret i32 0
}

define i32 @sdiv_iptr_poison() {
  %x = sdiv iptr poison, 3
  ret i32 0
}

define i32 @srem_iptr_poison() {
  %x = srem iptr 7, poison
  ret i32 0
}

define i32 @icmp_slt_iptr_numbers() {
  %x = icmp slt iptr 1, 2
  ret i32 0
}

define i32 @icmp_slt_iptr_poison() {
  %x = icmp slt iptr poison, 2
  ret i32 0
}

; the operations that read no sign are supported, and strict in poison
define i32 @lshr_iptr_poison() {
  %x = lshr iptr poison, 1
  ret i32 0
}

define i32 @icmp_ult_iptr_poison() {
  %x = icmp ult iptr poison, 2
  ret i32 0
}

; a conversion to a floating-point type other than float and double
define i32 @sitofp_half_numbers() {
  %x = sitofp i32 1 to half
  ret i32 0
}

define i32 @sitofp_half_poison() {
  %x = sitofp i32 poison to half
  ret i32 0
}

define i32 @uitofp_fp128_poison() {
  %x = uitofp i32 poison to fp128
  ret i32 0
}

define i32 @sitofp_double_poison() {
  %x = sitofp i32 poison to double
  ret i32 0
}

; ASSERT FAILS: call i32 @frem_numbers()
; ASSERT FAILS: call i32 @frem_poison()
; ASSERT FAILS: call i32 @frem_float_poison()
; ASSERT FAILS: call i32 @frem_vector_poison()
; ASSERT FAILS: call i32 @ashr_iptr_numbers()
; ASSERT FAILS: call i32 @ashr_iptr_poison()
; ASSERT FAILS: call i32 @sdiv_iptr_poison()
; ASSERT FAILS: call i32 @srem_iptr_poison()
; ASSERT FAILS: call i32 @icmp_slt_iptr_numbers()
; ASSERT FAILS: call i32 @icmp_slt_iptr_poison()
; ASSERT EQ: i32 0 = call i32 @lshr_iptr_poison()
; ASSERT EQ: i32 0 = call i32 @icmp_ult_iptr_poison()
; ASSERT FAILS: call i32 @sitofp_half_numbers()
; ASSERT FAILS: call i32 @sitofp_half_poison()
; ASSERT FAILS: call i32 @uitofp_fp128_poison()
; ASSERT EQ: i32 0 = call i32 @sitofp_double_poison()
