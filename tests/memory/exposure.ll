; Exposure: the five functions of the experiment with LLVM recorded in
; notes/vellvm-refinement.md (section 12; decision 24, C43), with the
; results the provenance RFC gives (https://hackmd.io/@nikic/SJBt4mFCll).
;
; ptrtoint exposes the object its argument is based on; ptrtoaddr gives
; the same integer and exposes nothing; the pointer that inttoptr makes
; can stand only for an object that is exposed.
;
; In the experiment @ext and @sink are unknown functions.  Here they are
; defined and do nothing, so that the functions can be run: what a call
; that leaves the program observes is not tested by this file.

define void @ext() {
  ret void
}

define void @sink(i64 %a) {
  ret void
}

; 1. A dead ptrtoint, nothing else.
define i64 @dead_only() {
  %p = alloca i64
  store i64 1, ptr %p
  %d = ptrtoint ptr %p to i64
  call void @ext()
  %v = load i64, ptr %p
  ret i64 %v
}

; ASSERT EQ: i64 1 = call i64 @dead_only()

; 2. The dead ptrtoint exposes %p; the address is obtained without
; exposing; the pointer made of it stands for %p, so the store is seen by
; the load.  LLVM 23.1.6 at -O2 deletes the ptrtoint and returns 1.
define i64 @dead_plus_addr() {
  %p = alloca i64
  store i64 1, ptr %p
  %d = ptrtoint ptr %p to i64
  %a = ptrtoaddr ptr %p to i64
  %q = inttoptr i64 %a to ptr
  store i64 2, ptr %q
  %v = load i64, ptr %p
  ret i64 %v
}

; ASSERT EQ: i64 2 = call i64 @dead_plus_addr()

; 3. The same without the dead ptrtoint: %p is not exposed, and the store
; is undefined behaviour.
define i64 @addr_only() {
  %p = alloca i64
  store i64 1, ptr %p
  %a = ptrtoaddr ptr %p to i64
  %q = inttoptr i64 %a to ptr
  store i64 2, ptr %q                             ; <- UB @addr_only
  %v = load i64, ptr %p
  ret i64 %v
}

; ASSERT UB 56: call i64 @addr_only()

; 4. The address is passed on as an integer made by ptrtoaddr.
define i64 @addr_escapes() {
  %p = alloca i64
  store i64 1, ptr %p
  %a = ptrtoaddr ptr %p to i64
  call void @sink(i64 %a)
  %v = load i64, ptr %p
  ret i64 %v
}

; ASSERT EQ: i64 1 = call i64 @addr_escapes()

; 5. The same with ptrtoint.
define i64 @int_escapes() {
  %p = alloca i64
  store i64 1, ptr %p
  %a = ptrtoint ptr %p to i64
  call void @sink(i64 %a)
  %v = load i64, ptr %p
  ret i64 %v
}

; ASSERT EQ: i64 1 = call i64 @int_escapes()
