(** * The Sail x86-64 model (gebner/sail-x86) as an instance of the Sail layer. *)

From Stdlib Require Import ZArith List String.
From stdpp Require bitvector.definitions.
Require SailStdpp.Base SailStdpp.Values.
Require SailX86.x86_types SailX86.x86.
From Vellvm.Codegen Require Import Sail.Run.
Import ListNotations.
Local Open Scope Z_scope.

Module X86Regs <: RegStore SailX86.x86_types.Arch.
  Import SailX86.x86_types.  (* for the [register_beq_iffs] rewrite base *)
  Definition regstate := SailX86.x86_types.regstate.
  Definition reg_get := SailX86.x86_types.register_lookup.
  Definition reg_set := SailX86.x86_types.register_set.
  Lemma get_set_same r v s : reg_get r (reg_set r v s) = v.
  Proof. apply SailX86.x86_types.register_lookup_set. Qed.
  Lemma get_set_other r r' v s : r <> r' -> reg_get r (reg_set r' v s) = reg_get r s.
  Proof.
    intro H. apply SailX86.x86_types.irrelevant_register_set.
    destruct (SailX86.x86_types.register_beq r r') eqn:E; [|reflexivity].
    exfalso; apply H.
    destruct r, r'; cbn in E; try discriminate;
      autorewrite with register_beq_iffs in E; congruence.
  Qed.
End X86Regs.

Module X86 := Run SailX86.x86_types.Arch SailX86.x86_types.Interface X86Regs.

(** Model code is written with the model's own notations, imported only here. *)
Module Boot.
  Import SailStdpp.Base SailX86.x86_types SailX86.x86 Defs.

  (** [undefined] as the model's C emulators resolve it: [false], zero, the first constructor
      of an enumeration (the choice of index 0). stdpp's defaults are [true] and 1. *)
  Definition choice0 (ty : SailStdpp.Values.ChooseType) : SailStdpp.Values.choose_type ty :=
    match ty as t return SailStdpp.Values.choose_type t with
    | SailStdpp.Values.ChooseBool => false
    | SailStdpp.Values.ChooseInt | SailStdpp.Values.ChooseNat => 0
    | SailStdpp.Values.ChooseRange lo _ => lo
    | SailStdpp.Values.ChooseBitvector n => SailStdpp.Values.mword_of_int 0
    | ty => @stdpp.base.inhabitant _ (@SailStdpp.Values.choose_type_inhabited ty)
    end.

  Fixpoint det {A} (m : M A) : M A :=
    match m with
    | Interface.Ret x => Interface.Ret x
    | Interface.Next o k =>
        let k' := fun x => det (k x) in
        match o in Interface.outcome _ T return (T -> M A) -> M A with
        | Interface.Choose ty => fun k' => k' (choice0 ty)
        | o => fun k' => Interface.Next o k'
        end k'
    end.

  (** Every [bool] register [false]: with [init_regstate] as is, [in_vmx_non_root] is [true]
      and [fetch] exits to a nonexistent VMM. *)
  Definition regs0 : regstate :=
    fold_left (fun rs '(_, r) => register_set (R_bool r) false rs) register_bool_list init_regstate.

  Definition w64 (z : Z) : mword 64 := SailStdpp.Values.mword_of_int z.

  (** The start state of the model's user-mode emulator (usermode-emu/x86-sim.cpp):
      64-bit mode, CPL 3, EFER = SCE | LME | LMA | NXE, CR4.FSGSBASE. *)
  Definition boot (pc sp : Z) : M unit :=
    det (initialize_registers tt) >>
    det (x87_init tt) >>
    det (enable_features_all tt) >>
    write_reg cur_mode LongMode >>
    write_reg cur_cpl 3 >>
    read_reg SegCache >>= fun (c : vec SegDescCache 6) =>
    write_reg SegCache (vec_update_dec c CS ({[ (vec_access_dec c CS) with SegDescCache_seg_l := ('b"1") ]})) >>
    write_reg EFER (w64 0xD01) >>
    read_reg CR4 >>= fun (c4 : mword 64) =>
    write_reg CR4 (or_vec c4 (w64 0x10000)) >>
    write_reg RIP (w64 pc) >>
    read_reg GPR >>= fun (g : vec (mword 64) 16) =>
    write_reg GPR (vec_update_dec g RSP (w64 sp)).

  Definition step : M unit := det (SailX86.x86.step tt).

  Definition rax (rs : regstate) : mword 64 := vec_access_dec (register_lookup GPR rs) RAX.
  Definition rip (rs : regstate) : mword 64 := register_lookup RIP rs.
End Boot.

Definition x86_step : SailX86.x86_types.M unit := Boot.step.

(** Memory holding [bs] from [base], zero elsewhere. *)
Definition mem_of (base : Z) (bs : list Z) : Z -> bv 8 :=
  fun a => Z_to_bv 8 (if a <? base then 0 else nth (Z.to_nat (a - base)) bs 0).

Definition x86_init (pc sp : Z) (bs : list Z) : X86.sres unit :=
  X86.sail_exec (Boot.boot pc sp) (X86.mkS Boot.regs0 (mem_of pc bs)).

Fixpoint x86_steps (n : nat) (r : X86.sres unit) : X86.sres unit :=
  match n, r with
  | S n, X86.SDone _ s => x86_steps n (X86.sail_exec x86_step s)
  | _, r => r
  end.

(** [rax] and [rip], or the error. *)
Definition rax_rip (r : X86.sres unit) : (Z * Z) + string :=
  match r with
  | X86.SDone _ s => inl (bv_unsigned (Boot.rax (X86.s_regs s)), bv_unsigned (Boot.rip (X86.s_regs s)))
  | X86.SErr m => inr m
  end.

(** [mov rax, 5; add rax, 3] *)
Example x86_smoke :
  rax_rip (x86_steps 2 (x86_init 0x400000 0x800000
    [0x48; 0xC7; 0xC0; 5; 0; 0; 0; 0x48; 0x83; 0xC0; 3])) = inl (8, 0x40000B).
Proof. vm_compute. reflexivity. Qed.
