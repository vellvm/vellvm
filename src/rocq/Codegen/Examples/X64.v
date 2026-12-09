(** * x86-64 examples: the Sail x86-64 model runs machine code. *)

From Stdlib Require Import ZArith List String.
From Vellvm.Codegen Require Import X86.SailInst.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint x86_steps (n : nat) (r : X86.sres unit) : X86.sres unit :=
  match n, r with
  | S n, X86.SDone _ s => x86_steps n (X86.sail_exec x86_step s)
  | _, r => r
  end.

(** [mov rax, 5; add rax, 3] *)
Example x86_smoke :
  rax_rip (x86_steps 2 (x86_init 0x400000 0x800000
    [0x48; 0xC7; 0xC0; 5; 0; 0; 0; 0x48; 0x83; 0xC0; 3])) = inl (8, 0x40000B).
Proof. vm_compute. reflexivity. Qed.
