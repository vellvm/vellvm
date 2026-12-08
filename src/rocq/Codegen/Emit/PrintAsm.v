(** * GNU assembler text for an [image] (functions only; the stub lives in the start file).
    Unverified by design: [tests/codegen/run.sh] checks it against [img_bytes]. *)

From Stdlib Require Import ZArith List String Ascii PArith.
From Vellvm Require Import Utils.StringUtil Numeric.Integers.
From Vellvm.Codegen Require Import Sem.Word Sem.FunSem RISCV.Instr Emit.Image Emit.Layout.
Import ListNotations.
Open Scope string_scope.

Definition nl : string := String (ascii_of_nat 10) EmptyString.
Definition line (s : string) : string := String (ascii_of_nat 9) EmptyString ++ s ++ nl.

Section P.
  Context (names : list (fname * string)).
  Definition sym (f : fname) : string :=
    match find (fun '(g, _) => Pos.eqb f g) names with Some (_, s) => s | None => "f" ++ show_Z (Zpos f) end.
  Definition label_text (l : label) : string :=
    match l with
    | LFun f => sym f
    | LBlock f b => ".L" ++ show_Z (Zpos f) ++ "_" ++ show_Z (Zpos b)
    | LOom => "__cg_oom"
    end.

  Definition labels_at (img : image) (a : Z) : list label :=
    map snd (filter (fun '(a', _) => Z.eqb a a') (rev (img_labels img))).

  Definition target (img : image) (pc : Z) (i : rv_instr) : string :=
    let t := match i with BR _ _ _ off | JAL _ off => (pc + off)%Z | _ => pc end in
    match labels_at img t with l :: _ => label_text l | [] => "?" end.

  Definition pr_label (l : label) : string :=
    match l with
    | LFun f => let s := sym f in
        line (".globl " ++ s) ++ line (".type " ++ s ++ ", @function") ++ s ++ ":" ++ nl
    | LOom => ""
    | l => label_text l ++ ":" ++ nl
    end.

  Definition print_image (img : image) : string :=
    line ".option norvc" ++ line ".option norelax" ++ line ".text" ++ line ".p2align 2" ++
    String.concat "" (map (fun '(k, i) =>
      let pc := (img_base img + 4 * Z.of_nat k)%Z in
      String.concat "" (map pr_label (labels_at img pc)) ++ line (rv_print (target img pc i) i))
      (skipn 3 (combine (seq 0 (List.length (img_code img))) (img_code img)))).
End P.

Definition hex_digit (n : Z) : string := String (ascii_of_nat (Z.to_nat (if (n <? 10)%Z then 48 + n else 87 + n))) "".
Definition hex_byte (b : i8) : string := hex_digit (unsigned b / 16) ++ hex_digit (unsigned b mod 16).
Definition img_hex (img : image) : string := String.concat "" (map hex_byte (img_bytes img)).
