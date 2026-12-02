; LLVM's default layout (LangRef, "Data Layout"): 64-bit pointers,
; i64:32:64, so an i64 is 4-byte aligned in a struct; i128 has no entry and
; takes the largest integer's alignment; x86_fp80 has none and is aligned
; to the power of two above its size.

target datalayout = "e"

; The offset of field 1 of a struct type, and the size of a type (the
; offset of element 1 of an array of it), read off getelementptr on null.
define i64 @off_i8_i64() {
  %p = getelementptr { i8, i64 }, ptr null, i32 0, i32 1
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

define i64 @size_i8_i64() {
  %p = getelementptr { i8, i64 }, ptr null, i32 1
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

define i64 @size_ptr() {
  %p = getelementptr ptr, ptr null, i32 1
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

define i64 @off_i8_ptr() {
  %p = getelementptr { i8, ptr }, ptr null, i32 0, i32 1
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

define i64 @size_fp80() {
  %p = getelementptr x86_fp80, ptr null, i32 1
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

define i64 @off_i8_vec() {
  %p = getelementptr { i8, <4 x i32> }, ptr null, i32 0, i32 1
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

define i64 @size_i8() {
  %p = getelementptr { i8 }, ptr null, i32 1
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

define i64 @off_i8_i128() {
  %p = getelementptr { i8, i128 }, ptr null, i32 0, i32 1
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

; A packed struct ignores alignment whatever the layout.
define i64 @off_packed() {
  %p = getelementptr <{ i8, i64 }>, ptr null, i32 0, i32 1
  %i = ptrtoint ptr %p to i64
  ret i64 %i
}

; A struct with a pointer written to memory and read back: the bytes of
; the fields are where the layout puts them.
define i32 @roundtrip() {
  %a = alloca { i8, ptr, i32 }
  %x = alloca i32
  store i32 41, ptr %x
  %v0 = insertvalue { i8, ptr, i32 } poison, i8 1, 0
  %v1 = insertvalue { i8, ptr, i32 } %v0, ptr %x, 1
  %v2 = insertvalue { i8, ptr, i32 } %v1, i32 1, 2
  store { i8, ptr, i32 } %v2, ptr %a
  %fp = getelementptr { i8, ptr, i32 }, ptr %a, i32 0, i32 1
  %p = load ptr, ptr %fp
  %fi = getelementptr { i8, ptr, i32 }, ptr %a, i32 0, i32 2
  %i = load i32, ptr %fi
  %y = load i32, ptr %p
  %r = add i32 %y, %i
  ret i32 %r
}

; A load with no stated alignment needs the ABI alignment of its type:
; here an i64 at an address that is 4 mod 8.
define i64 @load_i64_at_4() {
  %a = alloca [16 x i8], align 8
  %q = getelementptr i8, ptr %a, i64 4
  store i64 5, ptr %q, align 4
  %v = load i64, ptr %q
  ret i64 %v
}

; ASSERT EQ: i64 4 = call i64 @off_i8_i64()
; ASSERT EQ: i64 12 = call i64 @size_i8_i64()
; ASSERT EQ: i64 8 = call i64 @size_ptr()
; ASSERT EQ: i64 8 = call i64 @off_i8_ptr()
; ASSERT EQ: i64 16 = call i64 @size_fp80()
; ASSERT EQ: i64 16 = call i64 @off_i8_vec()
; ASSERT EQ: i64 1 = call i64 @size_i8()
; ASSERT EQ: i64 4 = call i64 @off_i8_i128()
; ASSERT EQ: i64 1 = call i64 @off_packed()
; ASSERT EQ: i32 42 = call i32 @roundtrip()
; ASSERT EQ: i64 5 = call i64 @load_i64_at_4()
