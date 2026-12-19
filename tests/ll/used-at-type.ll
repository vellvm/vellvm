; An expression that has a type of its own is used at that type: an
; operation at the type of its result, an aggregate literal at the type
; its elements make up, and an inserted element at the type of the field
; or lane.  Each ill-formed use below comes twice, with a poison operand
; and with a number in its place: both fail.  Before, the poison one
; returned.  None of the failing programs is valid IR.

; a nested operation at another type than its result's
define i32 @nested_poison() {
  %x = add i32 poison, 0
  %z = add i32 sitofp (i32 1 to float), %x
  ret i32 0
}

define i32 @nested_value() {
  %x = add i32 5, 0
  %z = add i32 sitofp (i32 1 to float), %x
  ret i32 0
}

; a struct literal whose fields do not make up the type of use
define i32 @struct_poison() {
  %x = add i32 poison, 0
  %y = extractvalue { float, float } { i32 %x, float 2.0 }, 1
  ret i32 0
}

define i32 @struct_value() {
  %x = add i32 5, 0
  %y = extractvalue { float, float } { i32 %x, float 2.0 }, 1
  ret i32 0
}

; the same for a vector literal
define i32 @vector_poison() {
  %x = add i32 poison, 0
  %y = extractelement <2 x float> <i32 %x, float 2.0>, i32 1
  ret i32 0
}

define i32 @vector_value() {
  %x = add i32 5, 0
  %y = extractelement <2 x float> <i32 %x, float 2.0>, i32 1
  ret i32 0
}

; an inserted element of another type than the field
define i32 @insertvalue_poison() {
  %x = add i32 poison, 0
  %z = insertvalue { float, float } { float 1.0, float 2.0 }, i32 %x, 0
  %w = extractvalue { float, float } %z, 1
  ret i32 0
}

define i32 @insertvalue_value() {
  %x = add i32 5, 0
  %z = insertvalue { float, float } { float 1.0, float 2.0 }, i32 %x, 0
  %w = extractvalue { float, float } %z, 1
  ret i32 0
}

; and than the lane
define i32 @insertelement_poison() {
  %x = add i32 poison, 0
  %z = insertelement <2 x float> <float 1.0, float 2.0>, i32 %x, i32 0
  %w = extractelement <2 x float> %z, i32 1
  ret i32 0
}

define i32 @insertelement_value() {
  %x = add i32 5, 0
  %z = insertelement <2 x float> <float 1.0, float 2.0>, i32 %x, i32 0
  %w = extractelement <2 x float> %z, i32 1
  ret i32 0
}

; well-formed uses still return
define i32 @nested_ok() {
  %z = add i32 zext (i1 true to i32), 41
  ret i32 %z
}

define float @struct_ok() {
  %y = extractvalue { float, float } { float 1.0, float 2.0 }, 1
  ret float %y
}

define i32 @insertvalue_ok() {
  %z = insertvalue { i32, float } { i32 1, float 2.0 }, i32 7, 0
  %w = extractvalue { i32, float } %z, 0
  ret i32 %w
}

define i32 @insertelement_ok() {
  %z = insertelement <2 x i32> <i32 1, i32 2>, i32 7, i32 0
  %w = extractelement <2 x i32> %z, i32 0
  ret i32 %w
}

; ASSERT FAILS: call i32 @nested_poison()
; ASSERT FAILS: call i32 @nested_value()
; ASSERT FAILS: call i32 @struct_poison()
; ASSERT FAILS: call i32 @struct_value()
; ASSERT FAILS: call i32 @vector_poison()
; ASSERT FAILS: call i32 @vector_value()
; ASSERT FAILS: call i32 @insertvalue_poison()
; ASSERT FAILS: call i32 @insertvalue_value()
; ASSERT FAILS: call i32 @insertelement_poison()
; ASSERT FAILS: call i32 @insertelement_value()
; ASSERT EQ: i32 42 = call i32 @nested_ok()
; ASSERT EQ: float 2.0 = call float @struct_ok()
; ASSERT EQ: i32 7 = call i32 @insertvalue_ok()
; ASSERT EQ: i32 7 = call i32 @insertelement_ok()
