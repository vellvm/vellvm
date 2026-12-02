; Big-endian layouts are not supported: the program is rejected before it
; runs.

target datalayout = "E-p:64:64"

define i32 @f() {
  ret i32 0
}

; ASSERT FAILS: call i32 @f()
