; malloc may return null (C11 7.22.3: "a null pointer").  In the model that
; is one of the answers to every malloc; the program carries on.  This is
; unlike an alloca that cannot be placed, which stops the program with an
; out-of-memory event (alloca-fail.ll).
;
; The executable semantics returns null only when the block's addresses do
; not exist (the finite model, when the address space is used up).
; `ASSERT NOHEAP ...` runs the call with another scheduler of the same
; model, under which every malloc returns null.
;
; Each function is also run as usual, for contrast.

declare ptr @malloc(i64)
declare void @free(ptr)

; A program that checks sees the failure and handles it.
define i32 @checked() {
  %m = call ptr @malloc(i64 4)
  %isnull = icmp eq ptr %m, null
  br i1 %isnull, label %fail, label %ok
ok:
  store i32 3, ptr %m
  %v = load i32, ptr %m
  call void @free(ptr %m)
  ret i32 %v
fail:
  ret i32 -1
}

; ASSERT EQ: i32 3 = call i32 @checked()
; ASSERT NOHEAP EQ: i32 -1 = call i32 @checked()

; free(null) does nothing, so freeing the result unchecked is fine.
define i32 @freed_unchecked() {
  %m = call ptr @malloc(i64 4)
  call void @free(ptr %m)
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @freed_unchecked()
; ASSERT NOHEAP EQ: i32 7 = call i32 @freed_unchecked()

; A program that does not check has UB when malloc fails.
define i32 @unchecked_store() {
  %m = call ptr @malloc(i64 4)
  store i32 3, ptr %m ; <- UB @unchecked_store
  call void @free(ptr %m)
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @unchecked_store()
; ASSERT NOHEAP UB 46: call i32 @unchecked_store()

define i32 @unchecked_load() {
  %m = call ptr @malloc(i64 4)
  %v = load i32, ptr %m ; <- UB @unchecked_load
  ret i32 7
}

; ASSERT NOHEAP UB 56: call i32 @unchecked_load()

; The failure is not an event: nothing stops, and a later malloc is asked
; again.  (Here both fail.)
define i32 @two() {
  %m = call ptr @malloc(i64 4)
  %n = call ptr @malloc(i64 4)
  %a = icmp eq ptr %m, null
  %b = icmp eq ptr %n, null
  %both = and i1 %a, %b
  %r = zext i1 %both to i32
  ret i32 %r
}

; ASSERT EQ: i32 0 = call i32 @two()
; ASSERT NOHEAP EQ: i32 1 = call i32 @two()

; malloc(0) may fail too.
define i32 @zero() {
  %m = call ptr @malloc(i64 0)
  %isnull = icmp eq ptr %m, null
  call void @free(ptr %m)
  %r = zext i1 %isnull to i32
  ret i32 %r
}

; ASSERT EQ: i32 0 = call i32 @zero()
; ASSERT NOHEAP EQ: i32 1 = call i32 @zero()

; The stack is not affected: allocas are placed as usual.
define i32 @stack_unaffected() {
  %a = alloca i32
  store i32 5, ptr %a
  %v = load i32, ptr %a
  ret i32 %v
}

; ASSERT NOHEAP EQ: i32 5 = call i32 @stack_unaffected()
