; A literal is tested against the type it is used at, and the vector and
; aggregate operations test their types before their operands are looked
; at.  Before, [add i32 null, %x] returned for a poison [%x] and failed
; for a number, so the program with the number did not refine the
; program with poison.  None of the failing programs is valid IR.

; null at an integer type
define i32 @null_poison() {
  %x = add i32 poison, 0
  %y = add i32 null, %x
  ret i32 0
}

define i32 @null_value() {
  %x = add i32 5, 0
  %y = add i32 null, %x
  ret i32 0
}

define i32 @null_icmp_poison() {
  %x = add i32 poison, 0
  %y = icmp eq i32 %x, null
  ret i32 0
}

define i32 @null_icmp_value() {
  %x = add i32 5, 0
  %y = icmp eq i32 %x, null
  ret i32 0
}

; a boolean at a floating-point type
define i32 @bool_at_float() {
  %y = select i1 true, float true, float 1.0
  ret i32 0
}

; a struct literal at another struct type
define i32 @struct_at_another() {
  %y = extractvalue { i32, i32 } { i32 1, float 2.0 }, 0
  ret i32 %y
}

; an array literal whose elements are not of one type
define i32 @array_mixed() {
  %y = extractvalue [2 x i32] [i32 1, float 2.0], 0
  ret i32 %y
}

; a vector type has a lane at least: the element operations fail at
; a vector type of no lanes, on every operand
define i32 @extract_no_lanes() {
  %y = extractelement <0 x i32> poison, i32 0
  ret i32 0
}

define i32 @insert_no_lanes() {
  %y = insertelement <0 x i32> poison, i32 1, i32 0
  ret i32 0
}

; literals at their types
define i32 @well_typed() {
  %p = icmp eq ptr null, null
  %s = extractvalue { i32, [2 x i32] } { i32 1, [2 x i32] [i32 2, i32 3] }, 1, 1
  %v = extractelement <2 x i32> <i32 4, i32 5>, i32 1
  %z = extractvalue { i32, float } zeroinitializer, 0
  %a = add i32 %s, %v
  %b = add i32 %a, %z
  %c = select i1 %p, i32 %b, i32 0
  ret i32 %c
}

; ASSERT FAILS: call i32 @null_poison()
; ASSERT FAILS: call i32 @null_value()
; ASSERT FAILS: call i32 @null_icmp_poison()
; ASSERT FAILS: call i32 @null_icmp_value()
; ASSERT FAILS: call i32 @bool_at_float()
; ASSERT FAILS: call i32 @struct_at_another()
; ASSERT FAILS: call i32 @array_mixed()
; ASSERT FAILS: call i32 @extract_no_lanes()
; ASSERT FAILS: call i32 @insert_no_lanes()
; ASSERT EQ: i32 8 = call i32 @well_typed()
