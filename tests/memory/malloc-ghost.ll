; Heap ghosts (notes/ghost-allocations.md).  In the model a malloc may
; return a pointer and take no memory: the pointer is not null, accessing
; memory through it has no behaviour (the execution is stuck), and freeing
; it is allowed.  This is what lets an unused malloc/free pair be removed,
; with its null check folded to "not null".
;
; The executable semantics never makes a ghost.  `ASSERT HEAPGHOST ...`
; runs the call with another scheduler of the same model, one that makes
; every malloc a ghost, at the address the next real allocation will get.
;
; Each function is also run as usual, for contrast.

declare ptr @malloc(i64)
declare void @free(ptr)

; The pair that an optimizer removes: allocated, checked, freed, never
; accessed.  The ghost is not null, and freeing it is not an access.
define i32 @unused_pair() {
  %m = call ptr @malloc(i64 4)
  %isnull = icmp eq ptr %m, null
  br i1 %isnull, label %fail, label %ok
ok:
  call void @free(ptr %m)
  ret i32 7
fail:
  ret i32 -1
}

; ASSERT EQ: i32 7 = call i32 @unused_pair()
; ASSERT HEAPGHOST EQ: i32 7 = call i32 @unused_pair()

; Never freed either.
define i32 @leaked() {
  %m = call ptr @malloc(i64 4)
  ret i32 7
}

; ASSERT HEAPGHOST EQ: i32 7 = call i32 @leaked()

; A store or a load through a heap ghost has no behaviour.
define i32 @stored() {
  %m = call ptr @malloc(i64 4)
  store i32 1, ptr %m
  call void @free(ptr %m)
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @stored()
; ASSERT HEAPGHOST STUCK: call i32 @stored()

define i32 @loaded() {
  %m = call ptr @malloc(i64 4)
  %v = load i32, ptr %m
  ret i32 7
}

; ASSERT HEAPGHOST STUCK: call i32 @loaded()

; So does ptrtoint: the address of a ghost does not escape.
define i64 @exposed() {
  %m = call ptr @malloc(i64 4)
  %i = ptrtoint ptr %m to i64
  call void @free(ptr %m)
  ret i64 7
}

; ASSERT EQ: i64 7 = call i64 @exposed()
; ASSERT HEAPGHOST STUCK: call i64 @exposed()

; Freeing a ghost twice is UB, as for a real block: the first free drops
; its record.
define i32 @double_free() {
  %m = call ptr @malloc(i64 4)
  call void @free(ptr %m)
  call void @free(ptr %m) ; <- UB @double_free
  ret i32 7
}

; ASSERT UB 75: call i32 @double_free()
; ASSERT HEAPGHOST UB 75: call i32 @double_free()

; Freeing a pointer into the middle of a ghost is UB, as for a real block.
define i32 @free_interior() {
  %m = call ptr @malloc(i64 4)
  %q = getelementptr inbounds i8, ptr %m, i64 1
  call void @free(ptr %q) ; <- UB @free_interior
  ret i32 7
}

; ASSERT UB 86: call i32 @free_interior()
; ASSERT HEAPGHOST UB 86: call i32 @free_interior()

; A ghost reserves nothing: the alloca that follows is put at its address.
; Freeing the ghost leaves that object alone.
define i32 @stack_object_at_ghost() {
  %m = call ptr @malloc(i64 4)
  %a = alloca i32
  store i32 3, ptr %a
  call void @free(ptr %m)
  %v = load i32, ptr %a
  ret i32 %v
}

; ASSERT EQ: i32 3 = call i32 @stack_object_at_ghost()
; ASSERT HEAPGHOST EQ: i32 3 = call i32 @stack_object_at_ghost()

; The stack is not affected: allocas are real under this scheduler.
define i32 @stack_unaffected() {
  %a = alloca i32
  store i32 5, ptr %a
  %v = load i32, ptr %a
  ret i32 %v
}

; ASSERT HEAPGHOST EQ: i32 5 = call i32 @stack_unaffected()
