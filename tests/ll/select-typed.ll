; select checks its types before it looks at its operands: the arms have
; one type, and the condition is an i1, or a vector of i1 with as many
; lanes as the arms.  A select that is not well typed fails on numbers
; and on poison alike; before, a poison condition gave poison whatever
; its type.

define i32 @cond_i32_numbers() {
  %x = select i32 1, i32 1, i32 2
  ret i32 0
}
define i32 @cond_i32_poison() {
  %x = select i32 poison, i32 1, i32 2
  ret i32 0
}
define i32 @arms_differ_numbers() {
  %x = select i1 true, i32 1, i64 2
  ret i32 0
}
define i32 @arms_differ_poison() {
  %x = select i1 poison, i32 1, i64 2
  ret i32 0
}
define i32 @lanes_differ_poison() {
  %x = select <2 x i1> poison, <3 x i32> <i32 1, i32 2, i32 3>, <3 x i32> <i32 4, i32 5, i32 6>
  ret i32 0
}
define i32 @vector_cond_scalar_arms() {
  %x = select <2 x i1> <i1 true, i1 false>, i32 1, i32 2
  ret i32 0
}
define i32 @ok_scalar() {
  %x = select i1 true, i32 7, i32 2
  ret i32 %x
}
define i32 @ok_scalar_cond_vector_arms() {
  %x = select i1 false, <2 x i32> <i32 1, i32 2>, <2 x i32> <i32 3, i32 4>
  %y = extractelement <2 x i32> %x, i32 1
  ret i32 %y
}
define i32 @ok_vector() {
  %x = select <2 x i1> <i1 true, i1 false>, <2 x i32> <i32 1, i32 2>, <2 x i32> <i32 3, i32 4>
  %a = extractelement <2 x i32> %x, i32 0
  %b = extractelement <2 x i32> %x, i32 1
  %s = add i32 %a, %b
  ret i32 %s
}
define i32 @ok_vector_poison_cond() {
  %x = select <2 x i1> poison, <2 x i32> <i32 1, i32 2>, <2 x i32> <i32 3, i32 4>
  ret i32 0
}
define i32 @ok_struct_poison_cond() {
  %x = select i1 poison, {i32, i32} {i32 1, i32 2}, {i32, i32} {i32 3, i32 4}
  ret i32 0
}
; ASSERT FAILS: call i32 @cond_i32_numbers()
; ASSERT FAILS: call i32 @cond_i32_poison()
; ASSERT FAILS: call i32 @arms_differ_numbers()
; ASSERT FAILS: call i32 @arms_differ_poison()
; ASSERT FAILS: call i32 @lanes_differ_poison()
; ASSERT FAILS: call i32 @vector_cond_scalar_arms()
; ASSERT EQ: i32 7 = call i32 @ok_scalar()
; ASSERT EQ: i32 4 = call i32 @ok_scalar_cond_vector_arms()
; ASSERT EQ: i32 5 = call i32 @ok_vector()
; ASSERT EQ: i32 0 = call i32 @ok_vector_poison_cond()
; ASSERT EQ: i32 0 = call i32 @ok_struct_poison_cond()
