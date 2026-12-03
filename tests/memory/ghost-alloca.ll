; Ghost allocations (notes/ctrees-port.md, "Allocation failure and ghost
; allocations").  In the model an alloca may take no memory at all: the
; pointer it returns has an address, but accessing memory through it has no
; behaviour (the execution is stuck, which is neither an error nor UB).
;
; The executable semantics never makes a ghost.  `ASSERT GHOST ...` runs the
; call with another scheduler of the same model, one that makes every alloca
; a ghost, at the address the next real allocation will get.  `ASSERT STUCK`
; expects no behaviour.
;
; Each function is also run as usual, for contrast.

declare ptr @malloc(i64)
declare void @free(ptr)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)

; An alloca that is never accessed may be a ghost.
define i32 @unused() {
  %a = alloca i32
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @unused()
; ASSERT GHOST EQ: i32 7 = call i32 @unused()

; A store or a load through a ghost has no behaviour.
define i32 @stored() {
  %a = alloca i32
  store i32 1, ptr %a
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @stored()
; ASSERT GHOST STUCK: call i32 @stored()

define i32 @loaded() {
  %a = alloca i32
  %v = load i32, ptr %a
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @loaded()
; ASSERT GHOST STUCK: call i32 @loaded()

; ... also through a derived pointer, and in a callee.
define void @callee(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 2
  store i8 1, ptr %q
  ret void
}

define i32 @stored_in_callee() {
  %a = alloca i32
  call void @callee(ptr %a)
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @stored_in_callee()
; ASSERT GHOST STUCK: call i32 @stored_in_callee()

; The address of a ghost can be looked at.  It is not null.
define i1 @not_null() {
  %a = alloca i32
  %c = icmp eq ptr %a, null
  ret i1 %c
}

; ASSERT EQ: i1 false = call i1 @not_null()
; ASSERT GHOST EQ: i1 false = call i1 @not_null()

; A ghost reserves nothing, so two never-accessed allocas may have the same
; address.  (They never do in the executable semantics.)
define i1 @two_allocas_equal() {
  %a = alloca i32
  %b = alloca i32
  %c = icmp eq ptr %a, %b
  ret i1 %c
}

; ASSERT EQ: i1 false = call i1 @two_allocas_equal()
; ASSERT GHOST EQ: i1 true = call i1 @two_allocas_equal()

; A ghost has the bounds of the object it stands for: `inbounds` is checked
; against them.
define i1 @gep_in_bounds() {
  %a = alloca [2 x i32]
  %e = getelementptr inbounds i32, ptr %a, i64 2
  %c = icmp ne ptr %a, %e
  ret i1 %c
}

; ASSERT EQ: i1 true = call i1 @gep_in_bounds()
; ASSERT GHOST EQ: i1 true = call i1 @gep_in_bounds()

define i1 @gep_out_of_bounds() {
  %a = alloca [2 x i32]
  %e = getelementptr inbounds i32, ptr %a, i64 3
  %c = icmp ne ptr %a, %e
  ret i1 %c
}

; ASSERT EQ: i1 poison = call i1 @gep_out_of_bounds()
; ASSERT GHOST EQ: i1 poison = call i1 @gep_out_of_bounds()

; ptrtoint exposes the provenance, which would let an inttoptr pointer
; access the object: no behaviour on a ghost.
define i32 @exposed() {
  %a = alloca i32
  %i = ptrtoint ptr %a to i64
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @exposed()
; ASSERT GHOST STUCK: call i32 @exposed()

; Lifetime markers do not access the object.
define i32 @lifetime_only() {
  %a = alloca i32
  call void @llvm.lifetime.start.p0(ptr %a)
  call void @llvm.lifetime.end.p0(ptr %a)
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @lifetime_only()
; ASSERT GHOST EQ: i32 7 = call i32 @lifetime_only()

; Neither does a memcpy of length zero; one of nonzero length does.
define i32 @memcpy_zero() {
  %a = alloca i32
  %m = call ptr @malloc(i64 4)
  call void @llvm.memcpy.p0.p0.i64(ptr %a, ptr %m, i64 0, i1 false)
  call void @free(ptr %m)
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @memcpy_zero()
; ASSERT GHOST EQ: i32 7 = call i32 @memcpy_zero()

define i32 @memcpy_nonzero() {
  %a = alloca i32
  %m = call ptr @malloc(i64 4)
  store i32 3, ptr %m
  call void @llvm.memcpy.p0.p0.i64(ptr %a, ptr %m, i64 4, i1 false)
  call void @free(ptr %m)
  ret i32 7
}

; ASSERT EQ: i32 7 = call i32 @memcpy_nonzero()
; ASSERT GHOST STUCK: call i32 @memcpy_nonzero()

; The address of a ghost may be that of another object: here the heap block
; is put where the ghost is.  An access through the ghost still has no
; behaviour: it neither reaches the block nor is UB.
define i32 @overlaps_heap_block() {
  %a = alloca i32
  %m = call ptr @malloc(i64 4)
  store i32 3, ptr %m
  store i32 4, ptr %a
  %v = load i32, ptr %m
  call void @free(ptr %m)
  ret i32 %v
}

; ASSERT EQ: i32 3 = call i32 @overlaps_heap_block()
; ASSERT GHOST STUCK: call i32 @overlaps_heap_block()

; Control: the heap block itself is unaffected by the ghost at its address.
define i32 @heap_block_at_ghost() {
  %a = alloca i32
  %m = call ptr @malloc(i64 4)
  store i32 3, ptr %m
  %v = load i32, ptr %m
  call void @free(ptr %m)
  ret i32 %v
}

; ASSERT EQ: i32 3 = call i32 @heap_block_at_ghost()
; ASSERT GHOST EQ: i32 3 = call i32 @heap_block_at_ghost()

; Freeing a stack object is UB, and so is freeing a stack ghost, even when
; a heap block starts at its address.
define i32 @free_alloca() {
  %a = alloca i32
  %m = call ptr @malloc(i64 4)
  call void @free(ptr %a)                         ; <- UB @free_alloca
  ret i32 7
}

; ASSERT UB 187: call i32 @free_alloca()
; ASSERT GHOST UB 187: call i32 @free_alloca()

; A ghost pointer is a value like any other: it can be stored and loaded
; back.
define i1 @pointer_roundtrip() {
  %a = alloca i32
  %m = call ptr @malloc(i64 8)
  store ptr %a, ptr %m
  %p = load ptr, ptr %m
  %c = icmp eq ptr %a, %p
  call void @free(ptr %m)
  ret i1 %c
}

; ASSERT EQ: i1 true = call i1 @pointer_roundtrip()
; ASSERT GHOST EQ: i1 true = call i1 @pointer_roundtrip()
