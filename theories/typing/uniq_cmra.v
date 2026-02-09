Import EqNotations.
From iris.algebra Require Import auth cmra functions gmap dfrac_agree.
From iris.proofmode Require Import proofmode.
From iris.base_logic Require Import invariants.
From lrust.util Require Import basic discrete_fun.
From lrust.prophecy Require Import prophecy.
From lrust.lifetime Require Import lifetime_sig.

Implicit Type (𝔄: syn_type).

(** * Camera for Unique Borrowing *)

Definition uniqR: cmra := dfrac_agreeR (leibnizO ({𝔄: syn_type & proph 𝔄} * nat)).

Local Definition tok {𝔄} q (vπ: proph 𝔄) (d: nat) : uniqR :=
  @to_frac_agree (leibnizO _) q (existT 𝔄 vπ, d).

Definition uniqΣ: gFunctors := #[GFunctor uniqR].
Class uniqG Σ := UniqG { uniq_inG :: inG Σ uniqR }.
Global Instance subG_uniasqG Σ : subG uniqΣ Σ → uniqG Σ.
Proof. solve_inG. Qed.

(** * Iris Propositions *)

Section defs.
Context `{!invGS Σ, !prophG Σ, !uniqG Σ}.

Local Definition own_uniq {𝔄} γ q (vπ: proph 𝔄) d := own γ (tok q vπ d).

(** Value Observer *)
Definition val_obs {𝔄} γ (vπ: proph 𝔄) (d: nat) : iProp Σ :=
  own_uniq γ (1/2) vπ d.

(** Prophecy Controller *)
Local Definition val_obs2 {𝔄} γ (vπ: proph 𝔄) d : iProp Σ := own_uniq γ 1 vπ d.
Definition proph_ctrl {𝔄} γ (ξ: proph_var) (vπ: proph 𝔄) (d: nat) : iProp Σ :=
  (val_obs γ vπ d ∗ 1:[ξ]) ∨
  ((∃ (vπ': proph 𝔄) d', val_obs2 γ vπ' d') ∗ read_proph ξ :== vπ).
End defs.

Notation ".VO[ γ ]" := (val_obs γ) (at level 5, format ".VO[ γ ]") : bi_scope.
Local Notation ".VO2[ γ ]" := (val_obs2 γ)
  (at level 5, format ".VO2[ γ ]") : bi_scope.
Notation ".PC[ γ ]" := (proph_ctrl γ)
  (at level 5, format ".PC[ γ ]") : bi_scope.

(** * Lemmas *)

Section lemmas.
Context `{!invGS Σ, !prophG Σ, !uniqG Σ} {𝔄}.

Implicit Types (vπ: proph 𝔄).

Global Instance val_obs_timelesss γ vπ d : Timeless (.VO[γ] vπ d) := _.

Local Lemma own_uniq_agree γ q q' vπ d vπ' d' :
  own_uniq γ q vπ d -∗ own_uniq γ q' vπ' d' -∗ ⌜(q + q' ≤ 1)%Qp ∧ vπ = vπ' ∧ d = d'⌝.
Proof.
  iIntros "line line'". iDestruct (own_valid_2 with "line line'") as %Val.
  iPureIntro. move: Val.
  move/frac_agree_op_valid=> [?[= Eqvπ]?].
  rewrite <- (eq_sigT_snd Eqvπ). rewrite ->(proof_irrel _ (eq_refl 𝔄)). auto.
Qed.

Local Lemma vo_vo2 γ vπ d : .VO[γ] vπ d ∗ .VO[γ] vπ d ⊣⊢ .VO2[γ] vπ d.
Proof. by rewrite -own_op /tok -frac_agree_op Qp.half_half. Qed.

Local Lemma vo_pc γ ξ vπ d vπ' d' :
  .VO[γ] vπ d -∗ .PC[γ] ξ vπ' d' -∗ ⌜vπ = vπ'⌝ ∗ ⌜d = d'⌝ ∗ .VO2[γ] vπ d ∗ 1:[ξ].
Proof.
  iIntros "Vo [[Vo' ?]|[(%&%& Vo2) _]]";
  [|by iDestruct (own_uniq_agree with "Vo Vo2") as %[? _]].
  iDestruct (own_uniq_agree with "Vo Vo'") as %[_[->->]].
  do 2 (iSplit; [done|]). rewrite -vo_vo2. iFrame.
Qed.

(** Initialization *)

Lemma uniq_intro vπ d E :
  ↑prophN ⊆ E → proph_ctx ={E}=∗
    ∃ξ γ, ⌜pv_ty ξ =  𝔄⌝ ∗ .VO[γ] vπ d ∗ .PC[γ] ξ vπ d.
Proof.
  iIntros (?) "#PROPH".
  iMod (proph_intro 𝔄 with "PROPH") as (ξ) "[$ ξ]"; [done|].
  iMod (own_alloc (tok 1 _ _)) as (γ) "Vo2"; [done|].
  iDestruct (vo_vo2 with "Vo2") as "[$ Vo]".
  iLeft. auto with iFrame.
Qed.

Lemma uniq_change_gname γ ξ vπ vπ' d d' E :
    .VO[γ] vπ d -∗ .PC[γ] ξ vπ' d' ==∗
    ∃γ', .VO[γ'] vπ d ∗ .PC[γ'] ξ vπ' d' ∗
        (∀ vπ'' d'' d''', ▷ .PC[γ'] ξ vπ'' d'' ={E}=∗ ▷ .PC[γ] ξ vπ'' d''').
Proof.
  iIntros "Vo Pc".
  iDestruct (vo_pc with "Vo Pc") as (-> ->) "[Vo2 ξ]".
  iMod (own_alloc (tok 1 _ _)) as (γ') "Vo2'"; [done|]. iExists γ'.
  iDestruct (vo_vo2 with "Vo2'") as "[$ Vo]". iSplitL "ξ Vo".
  - iLeft. by iFrame.
  - iIntros "!>" (???) "[>[Vo ξ]|[Pc Eqz]]".
    + iLeft. iFrame. iMod (own_update with "Vo2") as "$";[|done]. by apply cmra_update_exclusive.
    + iRight. by iFrame.
Qed.

Lemma uniq_strip_later γ ξ vπ d vπ' d' :
  ▷ .VO[γ] vπ d -∗ ▷ .PC[γ] ξ vπ' d' -∗
    ◇ (⌜vπ = vπ'⌝ ∗ ⌜d = d'⌝ ∗ .VO[γ] vπ d ∗ .PC[γ] ξ vπ' d').
Proof.
  iIntros ">Vo [>[Vo' ?]|[>(%&%& Vo2) _]]";
  [|by iDestruct (own_uniq_agree with "Vo Vo2") as %[? _]].
  iDestruct (own_uniq_agree with "Vo Vo'") as %[_[->->]]. iModIntro.
  do 2 (iSplit; [done|]). iSplitL "Vo"; [done|]. iLeft. by iSplitL "Vo'".
Qed.

Lemma uniq_agree γ ξ vπ d vπ' d' :
  .VO[γ] vπ d -∗ .PC[γ] ξ vπ' d' -∗ ⌜vπ = vπ' ∧ d = d'⌝.
Proof.
  iIntros "Vo Pc". by iDestruct (vo_pc with "Vo Pc") as (->->) "?".
Qed.

Lemma uniq_proph_tok γ ξ vπ d vπ' d' :
  .VO[γ] vπ d -∗ .PC[γ] ξ vπ' d' -∗ .VO[γ] vπ d ∗ 1:[ξ] ∗ (1:[ξ] -∗ .PC[γ] ξ vπ' d').
Proof.
  iIntros "Vo Pc". iDestruct (vo_pc with "Vo Pc") as (->->) "[Vo2 $]".
  iDestruct (vo_vo2 with "Vo2") as "[$?]". iIntros "?". iLeft. iFrame.
Qed.

Lemma uniq_update γ ξ vπ'' d'' vπ d vπ' d' E :
  .VO[γ] vπ d -∗ .PC[γ] ξ vπ' d' ={E}=∗ .VO[γ] vπ'' d'' ∗ .PC[γ] ξ vπ'' d''.
Proof.
  iIntros "Vo Pc". iDestruct (vo_pc with "Vo Pc") as (->->) "[Vo2 ξ]".
  iMod (own_update _ _ (tok 1 vπ'' d'') with "Vo2") as "Vo2".
  { by apply cmra_update_exclusive. }
  iModIntro. iDestruct (vo_vo2 with "Vo2") as "[$?]". iLeft. iFrame.
Qed.

Lemma uniq_resolve γ ξ vπ d (v: 𝔄) d' E : ↑prophN ⊆ E →
  pv_ty ξ =  𝔄 →
  proph_ctx -∗ .VO[γ] vπ d -∗ .PC[γ] ξ (const v) d' ={E}=∗
    ⟨π, read_proph ξ π = vπ π⟩ ∗ ∀ d'', .PC[γ] ξ vπ d''.
Proof.
  iIntros (??) "PROPH Vo Pc". iDestruct (vo_pc with "Vo Pc") as (Eq <-) "[? ξ]". subst.
  iMod (proph_resolve _ _ (const v) _ 1 with "PROPH ξ []") as "[#? _]"; [ done.. |].
  iModIntro. iSplitR; [done|]. iIntros. iRight. iSplitL; [by iExists (const v), d|].
  by iApply proph_eqz_obs.
Qed.

Lemma uniq_preresolve γ ξ ζl uπ q vπ d vπ'' d'' E :
  pv_ty ξ =  𝔄 →
  ↑prophN ⊆ E → uπ ./ ζl →
  proph_ctx -∗ .VO[γ] vπ d -∗ .PC[γ] ξ vπ'' d'' -∗ q:+[ζl] ={E}=∗
    ⟨π, read_proph ξ π = uπ π⟩ ∗ q:+[ζl] ∗ ∀vπ' d', uπ :== vπ' -∗ .PC[γ] ξ vπ' d'.
Proof.
  iIntros (???) "PROPH Vo Pc ζl". iDestruct (vo_pc with "Vo Pc") as (<-<-) "[? ξ]". subst.
  iMod (proph_resolve with "PROPH ξ ζl") as "[#Obs $]"; [done|done|].
  iModIntro. iSplitR; [done|]. iIntros (??) "Eqz". iRight.
  iSplitR "Eqz"; [by iExists vπ, d|].
  by iDestruct (proph_eqz_modify with "Obs Eqz") as "?".
Qed.

Lemma proph_ctrl_eqz γ ξ vπ d : pv_ty ξ =  𝔄 →proph_ctx -∗ .PC[γ] ξ vπ d -∗ read_proph ξ :== vπ.
Proof. iIntros (<-) "#? [[_ ?]|[_ ?]]"; by [iApply proph_eqz_token|]. Qed.
End lemmas.

Lemma uniq_split `{!invGS Σ, !prophG Σ, !uniqG Σ} {𝔄} n γ ξ (vπ: proph 𝔄) d (vπ': proph 𝔄) d' E :
  ↑prophN ⊆ E →
  proph_ctx -∗ .VO[γ] vπ d -∗ .PC[γ] ξ vπ' d' ={E}=∗
  (∃ γl: vec _ n, [∗ nat] i < n, .VO[γl !!! i] (get_proj i ∘ vπ) d ∗ .PC[γl !!! i] (Proj ξ i) (get_proj i ∘ vπ') d')
  ∗ ∀ (vπ': proph 𝔄) d'', read_proph ξ :== vπ' -∗ .PC[γ] ξ vπ' d''.
Proof.
  iIntros (?) "#PROPH Vo Pc". iDestruct (vo_pc with "Vo Pc") as (<-<-) "[Vo2 ξ]".
  iSplitR "Vo2"; last first.
  { iIntros "!> %% Eqz". iRight. by iFrame. }
  iMod (proph_tok_split _ _ n with "PROPH ξ") as "ξ"=>//.
  set (i0 := 0).
  change ([∗ nat] i < n, 1:[Proj ξ i])%I with ([∗ nat] i < n, 1:[Proj ξ (Nat.tail_add i0 i)])%I.
  change (∃ γl, [∗ nat] i < n, .VO[γl !!! i] (get_proj i ∘ vπ) d ∗ .PC[γl !!! i] (Proj ξ i) (get_proj i ∘ vπ) d)%I
  with (∃ γl: vec _ n, [∗ nat] i < n, .VO[γl !!! i] (get_proj (Nat.tail_add i0 i) ∘ vπ) d ∗
                       .PC[γl !!! i] (Proj ξ (Nat.tail_add i0 i)) (get_proj (Nat.tail_add i0 i) ∘ vπ) d)%I.
  clearbody i0. iInduction n as [|n] "IH" forall (i0); [iExists [#]; by eauto|simpl].
  iDestruct "ξ" as "[ξ0 ξ]". iMod ("IH" $! (S _) with "ξ") as (γl) "?".
  iMod (own_alloc (tok 1 _ _)) as (γ0) "Vo2"; [done|]. iExists (γ0:::γl). simpl. iFrame.
  iDestruct (vo_vo2 with "Vo2") as "[$ ?]". iLeft. by iFrame.
Qed.

Global Opaque val_obs proph_ctrl.
