From Vellvm Require Import
  Params
  Implementations.DataLayout
  Implementations.Provenance
  Implementations.Pointer
  Implementations.Sizeof.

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
