; The aggregate operations and getelementptr decide whether they fail, or
; are undefined, before they look at an operand that may be poison.  Each
; ill-formed instruction below comes twice, with a poison operand and
; with a number in its place: both fail, or both are undefined.  Before,
; the poison one returned poison.  None of the ill-formed ones is valid
; IR.  The last group is well formed and still returns.

define i32 @gep_field_poison_base() {
  %q = getelementptr {i32, i32}, ptr poison, i32 0, i32 5
  ret i32 0
}

define i32 @gep_field_ptr_base(ptr %p) {
  %q = getelementptr {i32, i32}, ptr %p, i32 0, i32 5
  ret i32 0
}

define i32 @gep_poison_index_then_bad(ptr %p) {
  %q = getelementptr [4 x {i32, i32}], ptr %p, i32 0, i32 poison, i32 5
  ret i32 0
}

define i32 @gep_index_then_bad(ptr %p) {
  %q = getelementptr [4 x {i32, i32}], ptr %p, i32 0, i32 1, i32 5
  ret i32 0
}

define i32 @gep_poison_index_too_deep(ptr %p) {
  %q = getelementptr [4 x i32], ptr %p, i32 0, i32 poison, i32 0
  ret i32 0
}

define i32 @gep_index_too_deep(ptr %p) {
  %q = getelementptr [4 x i32], ptr %p, i32 0, i32 1, i32 0
  ret i32 0
}

define i32 @gep_bitvec_poison_index(ptr %p) {
  %q = getelementptr <8 x i1>, ptr %p, i32 poison, i32 1
  ret i32 0
}

define i32 @gep_bitvec_index(ptr %p) {
  %q = getelementptr <8 x i1>, ptr %p, i32 0, i32 1
  ret i32 0
}

define i32 @gep_bitvec_poison_base() {
  %q = getelementptr <8 x i1>, ptr poison, i32 0, i32 1
  ret i32 0
}

define i32 @gep_struct_poison_index(ptr %p) {
  %q = getelementptr {i32, i32}, ptr %p, i32 0, i32 poison
  ret i32 0
}

define i32 @gep_float_index_poison(ptr %p) {
  %q = getelementptr [4 x i32], ptr %p, i32 0, float poison
  ret i32 0
}

define i32 @gep_float_index_value(ptr %p) {
  %q = getelementptr [4 x i32], ptr %p, i32 0, float 1.0
  ret i32 0
}

define i32 @gep_nonptr_poison() {
  %q = getelementptr [4 x i32], i64 poison, i32 0
  ret i32 0
}

define i32 @gep_nonptr_value() {
  %q = getelementptr [4 x i32], i64 8, i32 0
  ret i32 0
}

define i32 @ee_float_index_poison_vec() {
  %x = extractelement <2 x i32> poison, float 1.0
  ret i32 0
}

define i32 @ee_float_index_vec() {
  %x = extractelement <2 x i32> <i32 1, i32 2>, float 1.0
  ret i32 0
}

define i32 @ee_nonvec_poison() {
  %x = extractelement i32 poison, i32 0
  ret i32 0
}

define i32 @ee_nonvec_value() {
  %x = extractelement i32 7, i32 0
  ret i32 0
}

define i32 @ie_float_index_poison() {
  %x = insertelement <2 x i32> <i32 1, i32 2>, i32 9, float poison
  ret i32 0
}

define i32 @ie_float_index_value() {
  %x = insertelement <2 x i32> <i32 1, i32 2>, i32 9, float 1.0
  ret i32 0
}

define i32 @sv_mask_poison() {
  %x = shufflevector <2 x i32> <i32 1, i32 2>, <2 x i32> <i32 3, i32 4>, i32 poison
  ret i32 0
}

define i32 @sv_mask_value() {
  %x = shufflevector <2 x i32> <i32 1, i32 2>, <2 x i32> <i32 3, i32 4>, i32 1
  ret i32 0
}

define i32 @sv_second_poison() {
  %x = shufflevector <2 x i32> <i32 1, i32 2>, i32 poison, <2 x i32> <i32 0, i32 1>
  ret i32 0
}

define i32 @sv_second_value() {
  %x = shufflevector <2 x i32> <i32 1, i32 2>, i32 3, <2 x i32> <i32 0, i32 1>
  ret i32 0
}

define i32 @ev_oob_poison() {
  %x = extractvalue [2 x i32] poison, 5
  ret i32 0
}

define i32 @ev_oob_value() {
  %x = extractvalue [2 x i32] [i32 1, i32 2], 5
  ret i32 0
}

define i32 @iv_oob_poison() {
  %x = insertvalue {i32, i32} poison, i32 1, 5
  ret i32 0
}

define i32 @iv_oob_value() {
  %x = insertvalue {i32, i32} {i32 1, i32 2}, i32 1, 5
  ret i32 0
}

define i32 @gep_poison_base_ok() {
  %q = getelementptr {i32, i32}, ptr poison, i32 0, i32 1
  ret i32 0
}

define i32 @gep_poison_index_ok(ptr %p) {
  %q = getelementptr [4 x {i32, i32}], ptr %p, i32 0, i32 poison, i32 1
  ret i32 0
}

define i32 @ee_poison_vec_ok() {
  %x = extractelement <2 x i32> poison, i32 1
  ret i32 0
}

define i32 @ee_poison_index_ok() {
  %x = extractelement <2 x i32> <i32 1, i32 2>, i32 poison
  ret i32 0
}

define i32 @ie_poison_index_ok() {
  %x = insertelement <2 x i32> <i32 1, i32 2>, i32 9, i64 poison
  ret i32 0
}

define i32 @sv_poison_mask_ok() {
  %x = shufflevector <2 x i32> <i32 1, i32 2>, <2 x i32> <i32 3, i32 4>, <2 x i32> poison
  ret i32 0
}

define i32 @ev_poison_ok() {
  %x = extractvalue [2 x i32] poison, 1
  ret i32 0
}

; ASSERT FAILS: call i32 @gep_field_poison_base()
; ASSERT FAILS: call i32 @gep_field_ptr_base(ptr null)
; ASSERT FAILS: call i32 @gep_poison_index_then_bad(ptr null)
; ASSERT FAILS: call i32 @gep_index_then_bad(ptr null)
; ASSERT FAILS: call i32 @gep_poison_index_too_deep(ptr null)
; ASSERT FAILS: call i32 @gep_index_too_deep(ptr null)
; ASSERT UB 39: call i32 @gep_bitvec_poison_index(ptr null)
; ASSERT UB 44: call i32 @gep_bitvec_index(ptr null)
; ASSERT UB 49: call i32 @gep_bitvec_poison_base()
; ASSERT FAILS: call i32 @gep_struct_poison_index(ptr null)
; ASSERT FAILS: call i32 @gep_float_index_poison(ptr null)
; ASSERT FAILS: call i32 @gep_float_index_value(ptr null)
; ASSERT FAILS: call i32 @gep_nonptr_poison()
; ASSERT FAILS: call i32 @gep_nonptr_value()
; ASSERT FAILS: call i32 @ee_float_index_poison_vec()
; ASSERT FAILS: call i32 @ee_float_index_vec()
; ASSERT FAILS: call i32 @ee_nonvec_poison()
; ASSERT FAILS: call i32 @ee_nonvec_value()
; ASSERT FAILS: call i32 @ie_float_index_poison()
; ASSERT FAILS: call i32 @ie_float_index_value()
; ASSERT FAILS: call i32 @sv_mask_poison()
; ASSERT FAILS: call i32 @sv_mask_value()
; ASSERT FAILS: call i32 @sv_second_poison()
; ASSERT FAILS: call i32 @sv_second_value()
; ASSERT UB 129: call i32 @ev_oob_poison()
; ASSERT UB 134: call i32 @ev_oob_value()
; ASSERT UB 139: call i32 @iv_oob_poison()
; ASSERT UB 144: call i32 @iv_oob_value()
; ASSERT EQ: i32 0 = call i32 @gep_poison_base_ok()
; ASSERT EQ: i32 0 = call i32 @gep_poison_index_ok(ptr null)
; ASSERT EQ: i32 0 = call i32 @ee_poison_vec_ok()
; ASSERT EQ: i32 0 = call i32 @ee_poison_index_ok()
; ASSERT EQ: i32 0 = call i32 @ie_poison_index_ok()
; ASSERT EQ: i32 0 = call i32 @sv_poison_mask_ok()
; ASSERT EQ: i32 0 = call i32 @ev_poison_ok()
