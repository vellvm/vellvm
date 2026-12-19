; A local is recorded with the type of its definition, and a use at
; another type fails whatever the value is.  Before, such a use failed
; for a number and returned for poison in its place, so the program with
; the number did not refine the program with poison.  None of the
; failing programs is valid IR.

; a local used at a type other than that of its definition
define i32 @use_poison() {
  %a = add i32 poison, 0
  %y = fadd float %a, 1.0
  ret i32 0
}

define i32 @use_value() {
  %a = add i32 5, 0
  %y = fadd float %a, 1.0
  ret i32 0
}

; a parameter is recorded at the type the call passes it at
define i32 @takes_float(float %a) {
  %y = fadd float %a, 1.0
  ret i32 0
}

define i32 @arg_poison() {
  %r = call i32 @takes_float(i32 poison)
  ret i32 %r
}

define i32 @arg_value() {
  %r = call i32 @takes_float(i32 5)
  ret i32 %r
}

; the result of a call is recorded at the type of the call
define i32 @returns_i32() {
  ret i32 7
}

define i32 @result_at_another_type() {
  %r = call float @returns_i32()
  %y = add i32 %r, 1
  ret i32 %y
}

; a use at the type of the definition
define i32 @well_typed(i32 %a) {
  %b = add i32 %a, 1
  %c = icmp eq i32 %b, 6
  %d = select i1 %c, i32 %b, i32 0
  ret i32 %d
}

; a call that names the type of the function has the type of its result
define i64 @through_function_type() {
  %r = call i64 (i64) @id64(i64 41)
  %s = add i64 %r, 1
  ret i64 %s
}

define i64 @id64(i64 %x) {
  ret i64 %x
}

; ASSERT FAILS: call i32 @use_poison()
; ASSERT FAILS: call i32 @use_value()
; ASSERT FAILS: call i32 @arg_poison()
; ASSERT FAILS: call i32 @arg_value()
; ASSERT FAILS: call i32 @result_at_another_type()
; ASSERT EQ: i32 6 = call i32 @well_typed(i32 5)
; ASSERT EQ: i64 42 = call i64 @through_function_type()
