; Functions as objects of their own kind.
;
; A function has an address and no contents: it cannot be read, written
; or freed.  Which function a call reaches is decided by the object its
; pointer may access, as for a load: the pointer must have the provenance
; of the function, or be made by inttoptr after the function was exposed
; (the provenance RFC, https://hackmd.io/@nikic/SJBt4mFCll).
; See also call.ll (poison, null and data-pointer callees).

declare void @free(ptr)

define i32 @seven() {
  ret i32 7
}

; Control: a call through a pointer that was stored and loaded.
define i32 @call_stored_pointer_ok() {
  %slot = alloca ptr
  store ptr @seven, ptr %slot
  %f = load ptr, ptr %slot
  %v = call i32 %f()
  ret i32 %v
}

; ASSERT EQ: i32 7 = call i32 @call_stored_pointer_ok()

; Control: the function is exposed, so the pointer inttoptr makes may call it.
define i32 @call_exposed_ok() {
  %i = ptrtoint ptr @seven to i64
  %f = inttoptr i64 %i to ptr
  %v = call i32 %f()
  ret i32 %v
}

; ASSERT EQ: i32 7 = call i32 @call_exposed_ok()

; The address is known but the function was never exposed.
define i32 @call_unexposed() {
  %a = ptrtoaddr ptr @seven to i64
  %f = inttoptr i64 %a to ptr
  %v = call i32 %f()                              ; <- UB @call_unexposed
  ret i32 %v
}

; ASSERT UB 41: call i32 @call_unexposed()

; A pointer into the function, not at its start.
define i32 @call_offset() {
  %f = getelementptr i8, ptr @seven, i64 1
  %v = call i32 %f()                              ; <- UB @call_offset
  ret i32 %v
}

; ASSERT UB 50: call i32 @call_offset()

; A pointer of another object, moved to the address of the function.
define i32 @call_other_provenance() {
  %x = alloca i8
  %xa = ptrtoaddr ptr %x to i64
  %fa = ptrtoaddr ptr @seven to i64
  %d = sub i64 %fa, %xa
  %f = getelementptr i8, ptr %x, i64 %d
  %v = call i32 %f()                              ; <- UB @call_other_provenance
  ret i32 %v
}

; ASSERT UB 63: call i32 @call_other_provenance()

; A function has no contents to read ...
define i8 @load_function() {
  %v = load i8, ptr @seven                        ; <- UB @load_function
  ret i8 %v
}

; ASSERT UB 71: call i8 @load_function()

; ... or to write ...
define i32 @store_function() {
  store i8 0, ptr @seven                          ; <- UB @store_function
  ret i32 0
}

; ASSERT UB 79: call i32 @store_function()

; ... and is not freed.
define i32 @free_function() {
  call void @free(ptr @seven)                     ; <- UB @free_function
  ret i32 0
}

; ASSERT UB 87: call i32 @free_function()
