; A module with no layout of its own takes that of the first module it is
; linked with that declares one.  In the test suite that is
; libll/printf.ll (arm64 macOS: i64:64-i128:128).

define i64 @off_i8_i64() {
  %p = getelementptr { i8, i64 }, ptr null, i32 0, i32 1
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

define i64 @off_i8_i128() {
  %p = getelementptr { i8, i128 }, ptr null, i32 0, i32 1
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

; ASSERT EQ: i64 8 = call i64 @off_i8_i64()
; ASSERT EQ: i64 16 = call i64 @off_i8_i128()
