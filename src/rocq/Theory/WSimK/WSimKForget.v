(** From the simulation at a world to [wsim].

    A simulation indexed by a world is a
    simulation of the ctrees library, for a label relation that does
    not mention the world, when

    - what is related at some world is related by it (results and
      questions);
    - for an answer the target receives, the source can receive one
      that it relates; and
    - the answers it relates are related at every world, from which
      the run then goes on in some world.

    The last is where the world is forgotten: the relation without a
    world has to be one that every world accepts.  This file is the
    one place where the development meets [wsim]: every refinement of
    Vellvm is stated with [wsimK], the ones with nothing to learn
    during a run at the world [unit] ([wsim_unit]).  With it the
    statements at a world reach the library's theorems about [wsim]:
    composition with a strong simulation on the left
    ([ssim_wsim_trans]) and, without angels, the traces
    ([wsim_tref]). *)

From Stdlib Require Import Program.Equality.
From Coinduction Require Import all.
From CTree Require Import CTree Eq Eq.WBisim Eq.WSim.
From Vellvm Require Import Theory.WSimK.WSimK.

Import CoindNotations.
Import CTree.
Import CTreeNotations.

Section Forget.
  (* target: [E], [C], [X]; source: [F], [D], [Y] *)
  Context {E F C D : Type -> Type} {X Y W : Type}.
  Variable ext : W -> W -> Prop.
  Variable L : @klrel E F X Y W.
  Variable Lf : lrel E F X Y.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  Hypothesis forget_RR : forall w x y, KRR L w x y -> RR Lf x y.
  Hypothesis forget_ask : forall w A B (e : E A) (f : F B), KRask L w e f -> Rask Lf e f.
  (* the source can receive an answer that [Lf] relates *)
  Hypothesis forget_rcv : forall w A B (e : E A) (f : F B) x y w',
      KRrcv L w e f x y w' -> exists y', Rrcv Lf e f x y'.
  (* what [Lf] relates, every world relates *)
  Hypothesis forget_back : forall w A B (e : E A) (f : F B) x y,
      Rrcv Lf e f x y -> exists w', KRrcv L w e f x y w'.

  Abbreviation wsimR := (wsimK ext L oom ub angt angs).

  Lemma at_world_forget w (l : @label E X) (l' : @label F Y) :
    build_rel (at_world L w) l l' -> build_rel Lf l l'.
  Proof.
    intros H. destruct H as [| A B e f HR | A B e f x y HR | x y HR].
    - constructor.
    - constructor. eapply forget_ask. exact HR.
    - destruct HR.
    - constructor. eapply forget_RR. exact HR.
  Qed.

  (* related at some world *)
  Let Rc (t : S E C X) (s : S F D Y) : Prop := exists w, wsimR w t s.

  Lemma wsFK_wsF w (t : S E C X) (s : S F D Y) :
    wsFK ext L oom ub angt angs wsimR w t s -> wsF Lf oom ub angt angs Rc t s.
  Proof.
    revert w t s.
    apply (@wsFK_ind' _ _ _ _ _ _ _ ext L oom ub angt angs wsimR
             (fun _ t s => wsF Lf oom ub angt angs Rc t s)).
    intros w t s (Hτ & Hv & Ha & Hr).
    apply wsF_step. split; [| split; [| split]].
    - intros t' TR. eapply srun_mono; [| exact (Hτ t' TR)].
      intros b s' [U | (w' & EX & [[e r] | [wi q]])].
      + now left.
      + right. left. split; [exact e | exists w'; exact r].
      + right. right. exact q.
    - intros l t' NT NR NA TR. eapply srun_mono; [| exact (Hv l t' NT NR NA TR)].
      intros b s1 [U | [o | (w' & l' & s2 & EX & T & HL & NAs & r)]];
        [now left | right; now left | right; right].
      exists l', s2. split; [exact T |]. split; [eapply at_world_forget; exact HL |].
      split; [exact NAs | exists w'; exact r].
    - intros Z e k AN TR. eapply srun_mono; [| exact (Ha Z e k AN TR)].
      intros b s' [U | (w' & x & EX & [[e' r] | [wi q]])].
      + now left.
      + right. exists x. left. split; [exact e' | exists w'; exact r].
      + right. exists x. right. exact q.
    - intros l t' RCV TR.
      destruct (Hr l t' RCV TR) as [U | [(l' & s2 & w' & T & HL) ALL]]; [now left | right].
      split.
      + destruct HL as [A B e f x y w' HR].
        destruct (forget_rcv _ _ _ _ _ _ _ _ HR) as (y' & HR').
        destruct (trans_rcv_inv T) as (g & SEQ & _).
        exists (rcv f y'), (Active (g y')). split.
        * rewrite SEQ. apply trans_rcv.
        * constructor. exact HR'.
      + intros l'' s3 T' HL'.
        destruct HL' as [| A B e f HR | A B e f x y HR | x y HR]; try contradiction.
        destruct (forget_back w _ _ _ _ _ _ HR) as (w'' & HK).
        exists w''. apply (ALL _ _ w'' T'). constructor. exact HK.
  Qed.

  (** The simulation at a world is a simulation. *)
  Theorem wsimK_wsim w (t : S E C X) (s : S F D Y) :
    wsimR w t s -> wsim Lf oom ub angt angs t s.
  Proof.
    intros H. assert (HR : Rc t s) by (exists w; exact H).
    clear w H. revert t s HR. unfold wsim at 1. coinduction R CIH.
    intros t s (w & H). cbn.
    eapply wsF_mono; [| eapply wsFK_wsF; apply wsimK_unfold; exact H].
    intros ? ? ?. now apply CIH.
  Qed.
End Forget.

(** ** The world [unit]

    At one world, with answers related as a label relation of the
    library says, the simulation at a world and [wsim] are the same.
    So a theorem of the library about [wsim] holds of [wsim_unit], and
    a refinement proved with [wsim] is one at a world with no change
    to its proof. *)
Section UnitWorld.
  Context {E F C D : Type -> Type} {X Y : Type}.
  Variable L : lrel E F X Y.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  Abbreviation ext1 := (@Logic.eq unit).

  Theorem wsim_unit_wsim (t : S E C X) (s : S F D Y) :
    wsim_unit L oom ub angt angs t s -> wsim L oom ub angt angs t s.
  Proof.
    apply wsimK_wsim; cbn.
    - intros _ x y H. exact H.
    - intros _ A B e f H. exact H.
    - intros _ A B e f x y _ H. exists y. exact H.
    - intros w A B e f x y H. exists tt. exact H.
  Qed.

  Let Rk (_ : unit) (t : S E C X) (s : S F D Y) : Prop := wsim L oom ub angt angs t s.

  Lemma wsF_wsFK (t : S E C X) (s : S F D Y) :
    wsF L oom ub angt angs (wsim L oom ub angt angs) t s ->
    wsFK ext1 (unit_klrel L) oom ub angt angs Rk tt t s.
  Proof.
    revert t s.
    apply (@wsF_ind' _ _ _ _ _ _ L oom ub angt angs (wsim L oom ub angt angs)
             (fun t s => wsFK ext1 (unit_klrel L) oom ub angt angs Rk tt t s)).
    intros t s (Hτ & Hv & Ha & Hr).
    apply wsFK_step. split; [| split; [| split]].
    - intros t' TR. eapply srun_mono; [| exact (Hτ t' TR)].
      intros b s' [U | [[e r] | [wi q]]].
      + now left.
      + right. exists tt. split; [reflexivity |]. left. split; [exact e | exact r].
      + right. exists tt. split; [reflexivity |]. right. exact q.
    - intros l t' NT NR NA TR. eapply srun_mono; [| exact (Hv l t' NT NR NA TR)].
      intros b s1 [U | [o | (l' & s2 & T & HL & NAs & r)]];
        [now left | right; now left | right; right].
      exists tt, l', s2. split; [reflexivity |]. split; [exact T |].
      split; [| split; [exact NAs | exact r]].
      destruct HL as [| A B e f HR | A B e f x y HR | x y HR].
      + constructor.
      + constructor. exact HR.
      + elim NR. exact I.
      + constructor. exact HR.
    - intros Z e k AN TR. eapply srun_mono; [| exact (Ha Z e k AN TR)].
      intros b s' [U | (x & [[e' r] | [wi q]])].
      + now left.
      + right. exists tt, x. split; [reflexivity |]. left. split; [exact e' | exact r].
      + right. exists tt, x. split; [reflexivity |]. right. exact q.
    - intros l t' RCV TR.
      destruct (Hr l t' RCV TR) as [U | [(l' & s2 & T & HL) ALL]]; [now left | right].
      split.
      + exists l', s2, tt. split; [exact T |].
        destruct HL as [| A B e f HR | A B e f x y HR | x y HR]; try contradiction.
        constructor. exact HR.
      + intros l'' s3 w' T' HK. destruct HK as [A B e f x y w' HR].
        apply (ALL _ _ T'). constructor. exact HR.
  Qed.

  Theorem wsim_wsim_unit (t : S E C X) (s : S F D Y) :
    wsim L oom ub angt angs t s -> wsim_unit L oom ub angt angs t s.
  Proof.
    assert (G : forall (w : unit) (t : S E C X) (s : S F D Y),
               Rk w t s -> wsimK ext1 (unit_klrel L) oom ub angt angs w t s).
    { unfold wsimK. coinduction R CIH. intros [] t0 s0 H0. cbn.
      eapply wsFK_mono; [| apply wsF_wsFK, wsim_unfold; exact H0].
      intros [] ? ? ?. now apply CIH. }
    intros H. apply (G tt). exact H.
  Qed.
End UnitWorld.

