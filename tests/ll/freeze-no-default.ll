; freeze of poison at a type that has no default value: the model has no
; value to draw, and the semantics reports an error (it used to be stuck).
define i32 @freeze_fp128() {
  %x = freeze fp128 poison
  ret i32 0
}

define i32 @freeze_i32() {
  %x = freeze i32 poison
  ret i32 0
}

; ASSERT FAILS: call i32 @freeze_fp128()
; ASSERT EQ: i32 0 = call i32 @freeze_i32()
