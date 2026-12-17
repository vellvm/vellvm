; Functions as objects of their own kind.
;
; A function has an address and no contents: it cannot be read, written
; or freed.

declare void @free(ptr)

define i32 @seven() {
  ret i32 7
}

; A function has no contents to read ...
define i8 @load_function() {
  %v = load i8, ptr @seven                        ; <- UB @load_function
  ret i8 %v
}

; ASSERT UB 14: call i8 @load_function()

; ... or to write ...
define i32 @store_function() {
  store i8 0, ptr @seven                          ; <- UB @store_function
  ret i32 0
}

; ASSERT UB 22: call i32 @store_function()

; ... and is not freed.
define i32 @free_function() {
  call void @free(ptr @seven)                     ; <- UB @free_function
  ret i32 0
}

; ASSERT UB 30: call i32 @free_function()
