; A malformed layout is rejected: 12 bits is not a whole number of bytes.

target datalayout = "e-p:64:12"

define i32 @f() {
  ret i32 0
}

; ASSERT FAILS: call i32 @f()
