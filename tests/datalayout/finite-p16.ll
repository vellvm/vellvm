; The finite model: addresses and iptr values are unsigned integers of the
; layout's pointer index width, here 16 bits.  `ASSERT FINITE ...` runs the
; call in the finite model; the plain assertions run it in the infinite
; one, where addresses are unbounded whatever the layout.
;
; An address outside [0, 2^16) does not exist in the finite model: the
; program stops, out of memory.

target datalayout = "e-p:16:16"

; A pointer takes 2 bytes in both models.
define i64 @size_ptr() {
  %p = getelementptr ptr, ptr null, i32 1
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

; ASSERT EQ: i64 2 = call i64 @size_ptr()
; ASSERT FINITE EQ: i64 2 = call i64 @size_ptr()

; Ordinary use of memory is the same.
define i32 @roundtrip() {
  %a = alloca { i8, ptr, i32 }
  %x = alloca i32
  store i32 41, ptr %x
  %fp = getelementptr { i8, ptr, i32 }, ptr %a, i32 0, i32 1
  store ptr %x, ptr %fp
  %p = load ptr, ptr %fp
  %y = load i32, ptr %p
  %r = add i32 %y, 1
  ret i32 %r
}

; ASSERT EQ: i32 42 = call i32 @roundtrip()
; ASSERT FINITE EQ: i32 42 = call i32 @roundtrip()

; The largest address exists; the next one does not.  (The index of a
; getelementptr is taken at the pointer index width, 16 bits, so the step
; is from a base address.)
define i64 @gep_from(i64 %base, i64 %n) {
  %b = inttoptr i64 %base to ptr
  %p = getelementptr i8, ptr %b, i64 %n
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

; ASSERT EQ: i64 65535 = call i64 @gep_from(i64 65534, i64 1)
; ASSERT FINITE EQ: i64 65535 = call i64 @gep_from(i64 65534, i64 1)
; ASSERT EQ: i64 65536 = call i64 @gep_from(i64 65535, i64 1)
; ASSERT FINITE OOM: call i64 @gep_from(i64 65535, i64 1)

define i64 @inttoptr_of(i64 %n) {
  %p = inttoptr i64 %n to ptr
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

; ASSERT FINITE EQ: i64 65535 = call i64 @inttoptr_of(i64 65535)
; ASSERT EQ: i64 65536 = call i64 @inttoptr_of(i64 65536)
; ASSERT FINITE OOM: call i64 @inttoptr_of(i64 65536)

; An object that does not fit in the address space cannot be allocated.
define i32 @alloca_of(i32 %n) {
  %a = alloca i8, i32 %n
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @alloca_of(i32 100)
; ASSERT FINITE EQ: i32 7 = call i32 @alloca_of(i32 100)
; ASSERT EQ: i32 7 = call i32 @alloca_of(i32 70000)
; ASSERT FINITE OOM: call i32 @alloca_of(i32 70000)

; Neither can objects that fit one by one but not together.
define i32 @two_allocas(i32 %n) {
  %a = alloca i8, i32 %n
  %b = alloca i8, i32 %n
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @two_allocas(i32 40000)
; ASSERT FINITE OOM: call i32 @two_allocas(i32 40000)

; malloc is different: when the block does not fit it returns null, and the
; program carries on.
declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @malloc_is_null(i64 %n) {
  %m = call ptr @malloc(i64 %n)
  %isnull = icmp eq ptr %m, null
  call void @free(ptr %m)
  %r = zext i1 %isnull to i32
  ret i32 %r
}

; ASSERT EQ: i32 0 = call i32 @malloc_is_null(i64 100)
; ASSERT FINITE EQ: i32 0 = call i32 @malloc_is_null(i64 100)
; ASSERT EQ: i32 0 = call i32 @malloc_is_null(i64 70000)
; ASSERT FINITE EQ: i32 1 = call i32 @malloc_is_null(i64 70000)

; The first block fits, the second does not.
define i32 @second_malloc_is_null(i64 %n) {
  %m = call ptr @malloc(i64 %n)
  %k = call ptr @malloc(i64 %n)
  %a = icmp eq ptr %m, null
  %b = icmp eq ptr %k, null
  %x = zext i1 %a to i32
  %y = zext i1 %b to i32
  %y2 = shl i32 %y, 1
  %r = or i32 %x, %y2
  ret i32 %r
}

; ASSERT EQ: i32 0 = call i32 @second_malloc_is_null(i64 40000)
; ASSERT FINITE EQ: i32 2 = call i32 @second_malloc_is_null(i64 40000)
