(** * A computing [typ -> dtyp] conversion.
    VeLLVM's [typ_to_dtyp] is defined by well-founded recursion and does not reduce under
    [vm_compute]. [cv_typ] is structural and agrees with [typ_to_dtyp []] on every type, so
    [convert_types p = cv_mcfg p] for programs without named types. *)

From Stdlib Require Import List FunctionalExtensionality.
From Vellvm Require Import Utils.ListUtil Syntax.LLVMAst Syntax.AstLib Syntax.CFG
  Syntax.DynamicTypes Syntax.Traversal Syntax.TypToDtyp.
Import ListNotations.

Definition cv_base (t : typ) : option dtyp_base :=
  match t with
  | TYPE_Function _ _ _ => Some DTYPE_Pointer
  | TYPE_I sz => Some (DTYPE_I sz)
  | TYPE_B sz => Some (DTYPE_B sz)
  | TYPE_Iptr => Some DTYPE_Iptr
  | TYPE_Pointer _ => Some DTYPE_Pointer
  | TYPE_Label => Some DTYPE_Label
  | TYPE_Token => Some DTYPE_Token
  | TYPE_Void => Some DTYPE_Void
  | TYPE_FP fp => Some (DTYPE_FP fp)
  | TYPE_Metadata => Some DTYPE_Metadata
  | TYPE_X86_mmx => Some DTYPE_X86_mmx
  | TYPE_Opaque => Some DTYPE_Opaque
  | _ => None
  end.

Fixpoint cv_typ (t : typ) : dtyp :=
  match cv_base t with
  | Some dt => dt
  | None =>
      match t with
      | TYPE_Array sz t => DTYPE_Array false sz (cv_typ t)
      | TYPE_Struct fs => DTYPE_Struct false (map cv_typ fs)
      | TYPE_Packed_struct fs => DTYPE_Struct true (map cv_typ fs)
      | TYPE_Vector sz t =>
          match cv_base t with
          | Some dt => if vector_dtyp_base_dec dt then DTYPE_Array true sz dt else DTYPE_Void
          | None => DTYPE_Void
          end
      | _ => DTYPE_Void
      end
  end.

Definition cv_mcfg (p : CFG.mcfg typ) : CFG.mcfg dtyp := tfmap cv_typ p.

Lemma base_option_nil t : typ_to_dtyp_base_option [] t = cv_base t.
Proof. rewrite typ_to_dtyp_base_option_equation; destruct t; reflexivity. Qed.

Lemma map_In_ext {A B} (l : list A) (g : forall x, In x l -> B) (f : A -> B) :
  (forall x H, g x H = f x) -> map_In l g = map f l.
Proof.
  revert g; induction l as [|a l IH]; intros g Hg; cbn; [reflexivity|].
  f_equal; [apply Hg | apply IH; intros; apply Hg].
Qed.

Lemma typ_to_dtyp_nil t : typ_to_dtyp [] t = cv_typ t.
Proof.
  induction t using typ_ind; rewrite typ_to_dtyp_equation, !base_option_nil; cbn;
    try rewrite IHt; try reflexivity;
    f_equal; apply map_In_ext; auto.
Qed.

Lemma convert_types_cv p : m_type_defs p = [] -> convert_types p = cv_mcfg p.
Proof.
  intros H; unfold convert_types, cv_mcfg, convert_typ, ConvertTyp_mcfg; rewrite H.
  replace (typ_to_dtyp []) with cv_typ; [reflexivity|].
  apply functional_extensionality; intros t; symmetry; apply typ_to_dtyp_nil.
Qed.
