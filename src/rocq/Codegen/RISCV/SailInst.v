(** * The generated Sail RV64 model as an instance of the Sail layer. *)

From Stdlib Require Import ZArith List String.
From stdpp Require bitvector.definitions.
Require SailStdpp.Base SailStdpp.Values.
Require Riscv.rv64d_types Riscv.rv64d.
From Vellvm Require Import Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word Sail.Run RISCV.Instr Emit.Image.
Import ListNotations.
Local Open Scope Z_scope.

Module RVRegs <: RegStore Riscv.rv64d_types.Arch.
  Import Riscv.rv64d_types.  (* for the [register_beq_iffs] rewrite base *)
  Definition regstate := Riscv.rv64d_types.regstate.
  Definition reg_get := Riscv.rv64d_types.register_lookup.
  Definition reg_set := Riscv.rv64d_types.register_set.
  Lemma get_set_same r v s : reg_get r (reg_set r v s) = v.
  Proof. apply Riscv.rv64d_types.register_lookup_set. Qed.
  Lemma get_set_other r r' v s : r <> r' -> reg_get r (reg_set r' v s) = reg_get r s.
  Proof.
    intro H. apply Riscv.rv64d_types.irrelevant_register_set.
    destruct (Riscv.rv64d_types.register_beq r r') eqn:E; [|reflexivity].
    exfalso; apply H.
    destruct r, r'; cbn in E; try discriminate;
      autorewrite with register_beq_iffs in E; congruence.
  Qed.
End RVRegs.

Module RV := Run Riscv.rv64d_types.Arch Riscv.rv64d_types.Interface RVRegs.

(** Model code is written with the model's own notations, imported only here. *)
Module Boot.
  Import SailStdpp.Base Riscv.rv64d_types Riscv.rv64d Defs.

  (** Resolve [Choose] with the type's default. Only for the model's register
      initializer, whose [undefined_*] values are choices. *)
  Fixpoint zero_choices {A} (m : M A) : M A :=
    match m with
    | Interface.Ret x => Interface.Ret x
    | Interface.Next o k =>
        let k' := fun x => zero_choices (k x) in
        match o in Interface.outcome _ T return (T -> M A) -> M A with
        | Interface.Choose ty =>
            fun k' => k' (@stdpp.base.inhabitant _ (@SailStdpp.Values.choose_type_inhabited ty))
        | o => fun k' => Interface.Next o k'
        end k'
    end.

  Definition w64 (z : Z) : mword 64 := SailStdpp.Values.mword_of_int z.

  (** The model's register initializer, the reset vector, the model's own [init_model]
      (configuration check and privileged-spec [reset]), then [sp] and the arguments. *)
  Definition boot (pc sp : Z) (args : list (mword 64)) : M unit :=
    zero_choices (sail_model_init tt) >>
    write_reg pc_reset_address (w64 pc) >>
    init_model "" >>
    write_reg x2 (w64 sp) >>
    fold_left (fun m '(r, v) => m >> write_reg (R_bitvector_64 r) v)
      (combine [x10; x11; x12; x13; x14; x15; x16; x17] args) (returnm tt).

  (** One instruction; the [bool] (whether the hart is waiting) is dropped. *)
  Definition step : M unit := try_step 0 true >>= fun _ => returnm tt.

  Definition get_x (r : register_bitvector_64) (rs : regstate) : mword 64 :=
    register_lookup (R_bitvector_64 r) rs.
  Definition get_pc (rs : regstate) : mword 64 := get_x PC rs.
  Definition get_a0 (rs : regstate) : mword 64 := get_x x10 rs.
End Boot.

Definition rv_step : Riscv.rv64d_types.M unit := Boot.step.

(** Memory: the image's code bytes from [img_base], zero elsewhere. *)
Definition mem_of_image (img : image) : Z -> bv 8 :=
  let bs := map (fun b : i8 => unsigned b) (img_bytes img) in
  let n := Z.of_nat (List.length bs) in
  fun a => let k := a - img_base img in
           Z_to_bv 8 (if ((0 <=? k) && (k <? n))%bool then nth (Z.to_nat k) bs 0 else 0).

Definition rv_init (img : image) (args : list (bv 64)) : RV.sstate :=
  let s0 := RV.mkS Riscv.rv64d_types.init_regstate (mem_of_image img) in
  match RV.sail_exec (Boot.boot (img_base img) (img_stk_top img) args) s0 with
  | RV.SDone _ s => s
  | RV.SErr _ => s0
  end.

Definition pc_of (s : RV.sstate) : Z := bv_unsigned (Boot.get_pc (RV.s_regs s)).

Definition halt_of (img : image) (s : RV.sstate) : option (bv 64) :=
  if pc_of s =? img_halt img then Some (Boot.get_a0 (RV.s_regs s)) else None.

Definition oom_of (img : image) (s : RV.sstate) : bool := pc_of s =? img_oom img.

(** Fuelled executable machine: the halting [a0] as a signed integer. *)
Fixpoint rv_loop (fuel : nat) (img : image) (s : RV.sstate) : option Z :=
  match fuel with
  | O => None
  | S fuel =>
      if oom_of img s then None else
      match halt_of img s with
      | Some v => Some (stdpp.bitvector.definitions.bv_signed v)
      | None => match RV.sail_exec rv_step s with
                | RV.SDone _ s' => rv_loop fuel img s'
                | RV.SErr _ => None
                end
      end
  end.

Definition rv_run (fuel : nat) (img : image) (args : list (bv 64)) : option Z :=
  rv_loop fuel img (rv_init img args).

Definition smoke_img : image := {|
  img_base := 0x80000000; img_code := [RI FADDI 10 0 5];
  img_halt := 0x80000004; img_oom := 0x80000008;
  img_stk_top := 0x81000000; img_stk_limit := 0x80F00000;
  img_fsz_l := []; img_ra_l := []; img_labels := [] |}.

Example rv_smoke : rv_run 2 smoke_img [] = Some 5.
Proof. vm_compute. reflexivity. Qed.
