; Where the interpreter is not complete with respect to the model:
; `getelementptr inbounds` through a pointer made by `inttoptr`.
;
; In the model the provenance of an `inttoptr` pointer is the answer of an
; angel: one of the objects exposed so far, or none.  The interpreter does
; not ask an angel; it gives the pointer a provenance of its own, and at an
; access through the pointer it decides which object that provenance stands
; for (late binding).  The value of the pointer keeps the interpreter's
; provenance, before and after such an access, and a pointer with it is
; based on no object on record.  So the bounds check of `inbounds` has
; nothing to check against, and the interpreter answers the result where the
; model may answer poison.  At a pointer that no access has bound it cannot
; do otherwise: a base one past the end of an object is at the first byte of
; its neighbour, and choosing the object by the address would be wrong for
; the model's other answer.  The interpreter refines the model here (it has
; fewer undefined behaviours); it does not report these.
; (notes/langref-questions.md, entry 9.)

; The only object exposed is %x.  Whatever the angel answers, %x or no
; object, a step of 100 elements is out of bounds, so %q is poison in the
; model and the branch on it is undefined behaviour.  The interpreter does
; not see it: %q is a pointer that is not null, and the function returns 0.
define i32 @inbounds_unbound() {
  %x = alloca i32
  store i32 7, ptr %x
  %xi = ptrtoint ptr %x to i64
  %p = inttoptr i64 %xi to ptr
  %q = getelementptr inbounds i32, ptr %p, i64 100
  %c = icmp eq ptr %q, null
  br i1 %c, label %a, label %b                    ; UB in the model, not reported
a:
  ret i32 1
b:
  ret i32 0
}

; MODEL: UB on the line of the `br`.  INTERPRETER: returns 0.
; ASSERT EQ: i32 0 = call i32 @inbounds_unbound()

; The same after a load through %p.  The load is defined only if the angel
; answered %x, so in the model %q is out of the bounds of %x: poison, and
; the branch is undefined behaviour.  The interpreter has bound %p to %x in
; its table, but the bounds check does not consult the table.
define i32 @inbounds_bound() {
  %x = alloca i32
  store i32 7, ptr %x
  %xi = ptrtoint ptr %x to i64
  %p = inttoptr i64 %xi to ptr
  %v = load i32, ptr %p
  %q = getelementptr inbounds i32, ptr %p, i64 100
  %c = icmp eq ptr %q, null
  br i1 %c, label %a, label %b                    ; UB in the model, not reported
a:
  ret i32 1
b:
  ret i32 0
}

; MODEL: UB on the line of the `br`.  INTERPRETER: returns 0.
; ASSERT EQ: i32 0 = call i32 @inbounds_bound()

; Control: the same step from %x itself.  The pointer is based on %x on both
; sides and the interpreter reports the undefined behaviour.
define i32 @inbounds_direct() {
  %x = alloca i32
  store i32 7, ptr %x
  %q = getelementptr inbounds i32, ptr %x, i64 100
  %c = icmp eq ptr %q, null
  br i1 %c, label %a, label %b                    ; <- UB @inbounds_direct
a:
  ret i32 1
b:
  ret i32 0
}

; ASSERT UB 69: call i32 @inbounds_direct()
