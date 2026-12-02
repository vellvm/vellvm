; Failure of stack allocation (notes/ctrees-port.md, "Allocation failure
; and ghost allocations").  In the model an alloca may fail: the program
; then stops with an out-of-memory event, which is visible and is not UB.
;
; The executable semantics does not fail while an address is available.
; `ASSERT NOSTACK ...` runs the call with another scheduler of the same
; model, one in which every alloca fails.  `ASSERT OOM` expects the
; out-of-memory stop.
;
; Each function is also run as usual, for contrast.

declare ptr @malloc(i64)
declare void @free(ptr)

@g = global i32 5

; No alloca: nothing can fail.
define i32 @no_alloca() {
  %v = load i32, ptr @g
  ret i32 %v
}

; ASSERT EQ: i32 5 = call i32 @no_alloca()
; ASSERT NOSTACK EQ: i32 5 = call i32 @no_alloca()

; The failure is at the alloca, whether or not the object is used.
define i32 @unused() {
  %a = alloca i32
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @unused()
; ASSERT NOSTACK OOM: call i32 @unused()

define i32 @used() {
  %a = alloca i32
  store i32 1, ptr %a
  %v = load i32, ptr %a
  ret i32 %v
}

; ASSERT EQ: i32 1 = call i32 @used()
; ASSERT NOSTACK OOM: call i32 @used()

; An alloca that is not reached does not fail.
define i32 @not_reached(i1 %c) {
  br i1 %c, label %yes, label %no
yes:
  %a = alloca i32
  ret i32 1
no:
  ret i32 0
}

; ASSERT NOSTACK EQ: i32 0 = call i32 @not_reached(i1 false)
; ASSERT NOSTACK OOM: call i32 @not_reached(i1 true)

; The failure of a callee's alloca stops the caller too.
define i32 @in_callee() {
  %v = call i32 @unused()
  ret i32 %v
}

; ASSERT EQ: i32 7 = call i32 @in_callee()
; ASSERT NOSTACK OOM: call i32 @in_callee()

; Out of memory comes before the UB that would have followed.
define i32 @then_ub() {
  %a = alloca i32
  %q = getelementptr i32, ptr %a, i64 4
  store i32 1, ptr %q                             ; <- UB @then_ub
  ret i32 7
}

; ASSERT UB 71: call i32 @then_ub()
; ASSERT NOSTACK OOM: call i32 @then_ub()

; ... and UB that comes first is still UB.
define i32 @ub_first() {
  store i32 1, ptr null                           ; <- UB @ub_first
  %a = alloca i32
  ret i32 7
}

; ASSERT UB 80: call i32 @ub_first()
; ASSERT NOSTACK UB 80: call i32 @ub_first()

; Only stack allocation is concerned: the heap is as usual.
define i32 @heap_only() {
  %m = call ptr @malloc(i64 4)
  store i32 3, ptr %m
  %v = load i32, ptr %m
  call void @free(ptr %m)
  ret i32 %v
}

; ASSERT EQ: i32 3 = call i32 @heap_only()
; ASSERT NOSTACK EQ: i32 3 = call i32 @heap_only()

; A call puts its variadic arguments in a stack object of the callee's
; frame.  With none there is nothing to allocate; with some, the call
; itself may fail.  (As a ghost that object is written at once, so the
; ghost branch has no behaviour.)
define i32 @variadic(i32 %n, ...) {
  ret i32 %n
}

define i32 @calls_variadic_none() {
  %v = call i32 (i32, ...) @variadic(i32 1)
  ret i32 %v
}

define i32 @calls_variadic_some() {
  %v = call i32 (i32, ...) @variadic(i32 1, i32 2)
  ret i32 %v
}

; ASSERT EQ: i32 1 = call i32 @calls_variadic_none()
; ASSERT NOSTACK EQ: i32 1 = call i32 @calls_variadic_none()
; ASSERT GHOST EQ: i32 1 = call i32 @calls_variadic_none()
; ASSERT EQ: i32 1 = call i32 @calls_variadic_some()
; ASSERT NOSTACK OOM: call i32 @calls_variadic_some()
; ASSERT GHOST STUCK: call i32 @calls_variadic_some()
