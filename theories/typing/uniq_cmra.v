Import EqNotations.
From iris.algebra Require Import auth cmra functions gmap dfrac_agree.
From iris.proofmode Require Import proofmode.
From iris.base_logic Require Import invariants.
From lrust.util Require Import basic discrete_fun.
From lrust.prophecy Require Import prophecy.
From lrust.lifetime Require Import lifetime_sig.

Implicit Type (𝔄: syn_type).

(** * Camera for Unique Borrowing *)

Definition uniqR: cmra := dfrac_agreeR (leibnizO ({𝔄: syn_type & 𝔄} * nat)).

Local Definition tok {𝔄} q (v: 𝔄) (d: nat) : uniqR :=
  @to_frac_agree _ (leibnizO _) q (existT 𝔄 v, d).

Definition uniqΣ: gFunctors := #[GFunctor uniqR].
Class uniqG Σ := UniqG { uniq_inG :: inG Σ uniqR }.
Global Instance subG_uniasqG Σ : subG uniqΣ Σ → uniqG Σ.
Proof. solve_inG. Qed.

(** * Iris Propositions *)

Section defs.
Context `{!invGS Σ, !prophG Σ, !uniqG Σ}.

Local Definition own_uniq {𝔄} γ q (v: 𝔄) d := own γ (tok q v d).

(** Value Observer *)
Definition val_obs {𝔄} γ (v: 𝔄) (d: nat) : iProp Σ :=
  own_uniq γ (1/2) v d.

(** Prophecy Controller *)
Local Definition val_obs2 {𝔄} γ (v: 𝔄) d : iProp Σ := own_uniq γ 1 v d.
Definition proph_ctrl {𝔄} γ (ξ: proph_var) (v: 𝔄) (d: nat) : iProp Σ :=
  (val_obs γ v d ∗ 1:[ξ]) ∨
  ((∃ (v': 𝔄) d', val_obs2 γ v' d') ∗ ⟨π, read_proph ξ π = v⟩).
End defs.

Notation ".VO[ γ ]" := (val_obs γ) (at level 5, format ".VO[ γ ]") : bi_scope.
Local Notation ".VO2[ γ ]" := (val_obs2 γ)
  (at level 5, format ".VO2[ γ ]") : bi_scope.
Notation ".PC[ γ ]" := (proph_ctrl γ)
  (at level 5, format ".PC[ γ ]") : bi_scope.

(** * Lemmas *)

Section lemmas.
Context `{!invGS Σ, !prophG Σ, !uniqG Σ} {𝔄}.

Implicit Types (v: 𝔄).

Global Instance val_obs_timelesss γ v d : Timeless (.VO[γ] v d) := _.

Local Lemma own_uniq_agree γ q q' v d v' d' :
  own_uniq γ q v d -∗ own_uniq γ q' v' d' -∗ ⌜(q + q' ≤ 1)%Qp ∧ v = v' ∧ d = d'⌝.
Proof.
  iIntros "line line'". iDestruct (own_valid_2 with "line line'") as %Val.
  iPureIntro. move: Val.
  move/frac_agree_op_valid=> [?[= Eqv]?].
  rewrite <- (eq_sigT_snd Eqv). rewrite ->(proof_irrel _ (eq_refl 𝔄)). auto.
Qed.

Local Lemma vo_vo2 γ v d : .VO[γ] v d ∗ .VO[γ] v d ⊣⊢ .VO2[γ] v d.
Proof. by rewrite -own_op /tok -frac_agree_op Qp.half_half. Qed.

Local Lemma vo_pc γ ξ v d v' d' :
  .VO[γ] v d -∗ .PC[γ] ξ v' d' -∗ ⌜v = v'⌝ ∗ ⌜d = d'⌝ ∗ .VO2[γ] v d ∗ 1:[ξ].
Proof.
  iIntros "Vo [[Vo' ?]|[(%&%& Vo2) _]]";
  [|by iDestruct (own_uniq_agree with "Vo Vo2") as %[? _]].
  iDestruct (own_uniq_agree with "Vo Vo'") as %[_[->->]].
  do 2 (iSplit; [done|]). rewrite -vo_vo2. iFrame.
Qed.

(** Initialization *)

Lemma uniq_intro v d E :
  ↑prophN ⊆ E → proph_ctx ={E}=∗
    ∃ξ γ, ⌜pv_ty ξ =  𝔄⌝ ∗ .VO[γ] v d ∗ .PC[γ] ξ v d.
Proof.
  iIntros (?) "#PROPH".
  iMod (proph_intro 𝔄 with "PROPH") as (ξ) "[$ ξ]"; [done|].
  iMod (own_alloc (tok 1 _ _)) as (γ) "Vo2"; [done|].
  iDestruct (vo_vo2 with "Vo2") as "[$ Vo]".
  iLeft. auto with iFrame.
Qed.

Lemma uniq_change_gname γ ξ v v' d d' E :
    .VO[γ] v d -∗ .PC[γ] ξ v' d' ==∗
    ∃γ', .VO[γ'] v d ∗ .PC[γ'] ξ v' d' ∗
        (∀ v'' d'' d''', ▷ .PC[γ'] ξ v'' d'' ={E}=∗ ▷ .PC[γ] ξ v'' d''').
Proof.
  iIntros "Vo Pc".
  iDestruct (vo_pc with "Vo Pc") as (->->) "[Vo2 ξ]".
  iMod (own_alloc (tok 1 _ _)) as (γ') "Vo2'"; [done|]. iExists γ'.
  iDestruct (vo_vo2 with "Vo2'") as "[$ Vo]". iSplitL "ξ Vo".
  - iLeft. by iFrame.
  - iIntros "!>" (???) "[>[Vo ξ]|[Pc Eqz]]".
    + iLeft. iFrame. iMod (own_update with "Vo2") as "$";[|done]. by apply cmra_update_exclusive.
    + iRight. by iFrame.
Qed.

Lemma uniq_strip_later γ ξ v d v' d' :
  ▷ .VO[γ] v d -∗ ▷ .PC[γ] ξ v' d' -∗
    ◇ (⌜v = v'⌝ ∗ ⌜d = d'⌝ ∗ .VO[γ] v d ∗ .PC[γ] ξ v' d').
Proof.
  iIntros ">Vo [>[Vo' ?]|[>(%&%& Vo2) _]]";
  [|by iDestruct (own_uniq_agree with "Vo Vo2") as %[? _]].
  iDestruct (own_uniq_agree with "Vo Vo'") as %[_[->->]]. iModIntro.
  do 2 (iSplit; [done|]). iSplitL "Vo"; [done|]. iLeft. by iSplitL "Vo'".
Qed.

Lemma uniq_agree γ ξ v d v' d' :
  .VO[γ] v d -∗ .PC[γ] ξ v' d' -∗ ⌜v = v' ∧ d = d'⌝.
Proof.
  iIntros "Vo Pc". by iDestruct (vo_pc with "Vo Pc") as (->->) "?".
Qed.

Lemma uniq_proph_tok γ ξ v d v' d' :
  .VO[γ] v d -∗ .PC[γ] ξ v' d' -∗ .VO[γ] v d ∗ 1:[ξ] ∗ (1:[ξ] -∗ .PC[γ] ξ v' d').
Proof.
  iIntros "Vo Pc". iDestruct (vo_pc with "Vo Pc") as (->->) "[Vo2 $]".
  iDestruct (vo_vo2 with "Vo2") as "[$?]". iIntros "?". iLeft. iFrame.
Qed.

Lemma uniq_update γ ξ v'' d'' v d v' d' E :
  .VO[γ] v d -∗ .PC[γ] ξ v' d' ={E}=∗ .VO[γ] v'' d'' ∗ .PC[γ] ξ v'' d''.
Proof.
  iIntros "Vo Pc". iDestruct (vo_pc with "Vo Pc") as (->->) "[Vo2 ξ]".
  iMod (own_update _ _ (tok 1 v'' d'') with "Vo2") as "Vo2".
  { by apply cmra_update_exclusive. }
  iModIntro. iDestruct (vo_vo2 with "Vo2") as "[$?]". iLeft. iFrame.
Qed.

Lemma uniq_resolve γ ξ v d v' d' E : ↑prophN ⊆ E →
  pv_ty ξ =  𝔄 →
  proph_ctx -∗ .VO[γ] v d -∗ .PC[γ] ξ v' d' ={E}=∗
    ⟨π, read_proph ξ π = v⟩ ∗ ∀ d'', .PC[γ] ξ v d''.
Proof.
  iIntros (??) "PROPH Vo Pc". iDestruct (vo_pc with "Vo Pc") as (<- <-) "[? ξ]". subst.
  iMod (proph_resolve _ _ (const v) _ 1 with "PROPH ξ []") as "[#? _]"; [ done.. |].
  iModIntro. iSplitR; [done|]. iIntros. iRight. by iFrame.
Qed.

Lemma uniq_preresolve γ ξ ζl uπ q v d v'' d'' E :
  pv_ty ξ =  𝔄 →
  ↑prophN ⊆ E → uπ ./ ζl →
  proph_ctx -∗ .VO[γ] v d -∗ .PC[γ] ξ v'' d'' -∗ q:+[ζl] ={E}=∗
    ⟨π, read_proph ξ π = uπ π⟩ ∗ q:+[ζl] ∗ ∀v' d',  ⟨π, uπ π = v'⟩ -∗ .PC[γ] ξ v' d'.
Proof.
  iIntros (???) "PROPH Vo Pc ζl". iDestruct (vo_pc with "Vo Pc") as (-><-) "[? ξ]". subst.
  iMod (proph_resolve with "PROPH ξ ζl") as "[#Obs $]"; [done|done|].
  iModIntro. iSplitR; [done|]. iIntros (??) "Eqz". iRight.
  iFrame. iCombine "Obs Eqz" as "Obs'". iApply (proph_obs_impl with "Obs'"). intros ? [??]. congruence.
Qed.

Lemma proph_ctrl_eqz γ ξ v d E : pv_ty ξ =  𝔄 → ↑prophN ⊆ E →
  proph_ctx -∗ ▷ .PC[γ] ξ v d ={E}=∗ ⟨π, read_proph ξ π = v⟩.
Proof.
  iIntros (<- ?) "#PROPH [[_ >ξ]|[_ >$]]"; [|done].
  iMod (proph_resolve _ _ _ [] 1 with "PROPH ξ []") as "[$ _]"; [done| |done|done].
  apply proph_dep_const.
Qed.
End lemmas.

Lemma uniq_split `{!invGS Σ, !prophG Σ, !uniqG Σ} {𝔄} n γ ξ (v: 𝔄) d (v': 𝔄) d' E :
  ↑prophN ⊆ E →
  proph_ctx -∗ .VO[γ] v d -∗ .PC[γ] ξ v' d' ={E}=∗
  (∃ γl: vec _ n, [∗ nat] i < n, .VO[γl !!! i] (get_proj i v) d ∗ .PC[γl !!! i] (Proj ξ i) (get_proj i v') d')
  ∗ ∀ (v'': 𝔄) d'', ⟨π, read_proph ξ π = v''⟩ -∗ .PC[γ] ξ v'' d''.
Proof.
  iIntros (?) "#PROPH Vo Pc". iDestruct (vo_pc with "Vo Pc") as (-><-) "[Vo2 ξ]".
  iSplitR "Vo2"; last first.
  { iIntros "!> %% Eqz". iRight. by iFrame. }
  iMod (proph_tok_split _ _ n with "PROPH ξ") as "ξ"=>//.
  set (i0 := 0).
  change ([∗ nat] i < n, 1:[Proj ξ i])%I with ([∗ nat] i < n, 1:[Proj ξ (Nat.tail_add i0 i)])%I.
  change (∃ γl, [∗ nat] i < n, .VO[γl !!! i] (get_proj i v') d ∗ .PC[γl !!! i] (Proj ξ i) (get_proj i v') d)%I
  with (∃ γl: vec _ n, [∗ nat] i < n, .VO[γl !!! i] (get_proj (Nat.tail_add i0 i) v') d ∗
                       .PC[γl !!! i] (Proj ξ (Nat.tail_add i0 i)) (get_proj (Nat.tail_add i0 i) v') d)%I.
  clearbody i0. iInduction n as [|n] "IH" forall (i0); [iExists [#]; by eauto|simpl].
  iDestruct "ξ" as "[ξ0 ξ]". iMod ("IH" $! (S _) with "ξ") as (γl) "?".
  iMod (own_alloc (tok 1 _ _)) as (γ0) "Vo2"; [done|]. iExists (γ0:::γl). simpl. iFrame.
  iDestruct (vo_vo2 with "Vo2") as "[$ ?]". iLeft. by iFrame.
Qed.

Global Opaque val_obs proph_ctrl.
