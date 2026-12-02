From Stdlib Require Import ZArith.

From Vellvm Require Import
  Params
  Implementations.DataLayout
  Implementations.Provenance
  Implementations.Pointer
  Implementations.Sizeof
  Implementations.IPtrInfinite
  Implementations.IPtrFinite.

(** The parameters of the semantics: the data layout [dl] of the program
    (sizes and alignments) and the representation of pointer-sized integers
    [IP] (unbounded, or finite). *)
Definition ParamsV (dl : data_layout) {IP : IPtr} {IPT : @IPtrTheory IP} : Params :=
  {| IPTR := IP;
     PROV := ProvenanceV;
     SIZE := SizeofV dl;
     PTR := PointerV;
     P2I := PIV;
     IPTRT := IPT;
     PROVT := ProvenanceVTheory;
     SIZET := SizeofTheoryV dl;
     P2IT := PITheoryV |}.

(** The two models.

    Infinite: addresses and [iptr] values are unbounded integers.  A pointer
    still takes the layout's number of bytes in memory.

    Finite: they are unsigned integers of the layout's pointer index width
    (the width of an address; the pointer size itself, but for targets
    whose pointers carry more than an address). *)
Definition ParamsInfinite (dl : data_layout) : Params :=
  @ParamsV dl IPZ IPZTheory.

Definition ptr_index_bits (dl : data_layout) : positive :=
  (8 * dl.(dl_idx_size))%positive.

Definition ParamsFinite (dl : data_layout) : Params :=
  @ParamsV dl (IPBit (ptr_index_bits dl)) (IPBitTheory (ptr_index_bits dl)).
