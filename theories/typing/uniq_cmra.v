From iris.algebra Require Import auth cmra functions gmap dfrac_agree.
From iris.proofmode Require Import proofmode.
From iris.base_logic Require Import invariants.
From lrust.util Require Import basic discrete_fun.
From lrust.prophecy Require Import prophecy.
From lrust.lifetime Require Import lifetime_sig.

Implicit Type (𝔄: syn_type).

(** * Camera for Unique Borrowing *)

Definition uniqR: cmra := dfrac_agreeR (leibnizO ({ξ & proph (pv_ty ξ)} * nat)).

Local Definition tok ξ q vπ d : uniqR :=
  @to_frac_agree (leibnizO _) q (existT ξ vπ, d).

Definition uniqΣ: gFunctors := #[GFunctor uniqR].
Class uniqG Σ := UniqG { uniq_inG :: inG Σ uniqR }.
Global Instance subG_uniqG Σ : subG uniqΣ Σ → uniqG Σ.
Proof. solve_inG. Qed.

(** * Iris Propositions *)

Section defs.
Context `{!invGS Σ, !prophG Σ, !uniqG Σ}.

Local Definition own_uniq γ ξ q vπ d := own γ (tok ξ q vπ d).

(** Value Observer *)
Definition val_obs γ (ξ: proph_var) (vπ: proph (pv_ty ξ)) (d: nat) : iProp Σ :=
  own_uniq γ ξ (1/2) vπ d.

(** Prophecy Controller *)
Local Definition val_obs2 γ ξ vπ d : iProp Σ := own_uniq γ ξ 1 vπ d.
Definition proph_ctrl γ (ξ: proph_var) (vπ: proph (pv_ty ξ)) (d: nat) : iProp Σ :=
  (val_obs γ ξ vπ d ∗ 1:[ξ]) ∨ ((∃vπ' d', val_obs2 γ ξ vπ' d') ∗ read_proph ξ :== vπ).
End defs.

Notation ".VO[ γ , ξ ]" := (val_obs γ ξ) (at level 5, format ".VO[ γ , ξ ]") : bi_scope.
Local Notation ".VO2[ γ , ξ ]" := (val_obs2 γ ξ)
  (at level 5, format ".VO2[ γ , ξ ]") : bi_scope.
Notation ".PC[ γ , ξ ]" := (proph_ctrl γ ξ)
  (at level 5, format ".PC[ γ , ξ ]") : bi_scope.

(** * Lemmas *)

Section lemmas.
Context `{!invGS Σ, !prophG Σ, !uniqG Σ}.

Global Instance val_obs_timeless γ ξ vπ d : Timeless (.VO[γ,ξ] vπ d) := _.

Local Lemma own_uniq_agree γ ξ q q' vπ d vπ' d' :
  own_uniq γ ξ q vπ d -∗ own_uniq γ ξ q' vπ' d' -∗ ⌜(q + q' ≤ 1)%Qp ∧ vπ = vπ' ∧ d = d'⌝.
Proof.
  iIntros "line line'". iDestruct (own_valid_2 with "line line'") as %Val.
  iPureIntro. move: Val.
  move/frac_agree_op_valid=> [?[= Eqvπ]?].
  rewrite <- (eq_sigT_snd Eqvπ). rewrite ->(proof_irrel _ (eq_refl ξ)). simpl. auto.
Qed.

Local Lemma vo_vo2 ξ vπ d : .VO[ξ] vπ d ∗ .VO[ξ] vπ d ⊣⊢ .VO2[ξ] vπ d.
Proof.
  by rewrite -own_op -auth_frag_op discrete_fun_singleton_op singleton_op /item
    -frac_agree_op Qp.half_half.
Qed.

Local Lemma vo_pc ξ vπ d vπ' d' :
  .VO[ξ] vπ d -∗ .PC[ξ] vπ' d' -∗ ⌜vπ = vπ'⌝ ∗ ⌜d = d'⌝ ∗ .VO2[ξ] vπ d ∗ 1:[ξ].
Proof.
  iIntros "Vo [[Vo' ?]|[(%&%& Vo2) _]]";
  [|by iDestruct (own_uniq_agree with "Vo Vo2") as %[? _]].
  iDestruct (own_uniq_agree with "Vo Vo'") as %[_[->->]].
  do 2 (iSplit; [done|]). rewrite -vo_vo2. iFrame.
Qed.

(** Initialization *)

Lemma uniq_init `{!uniqPreG Σ} E :
  ↑uniqN ⊆ E → ⊢ |={E}=> ∃_: uniqG Σ, uniq_ctx.
Proof.
  move=> ?. iMod (own_alloc (● ε)) as (γ) "●ε"; [by apply auth_auth_valid|].
  set IUniqG := UniqG Σ _ γ. iExists IUniqG.
  iMod (inv_alloc _ _ uniq_inv with "[●ε]") as "?"; by [iExists ε|].
Qed.

Lemma uniq_intro {𝔄} (vπ: proph 𝔄) d E :
  ↑prophN ∪ ↑uniqN ⊆ E → proph_ctx -∗ uniq_ctx ={E}=∗ ∃ξi,
    let ξ := PrVar 𝔄 ξi in .VO[ξ] vπ d ∗ .PC[ξ] vπ d.
Proof.
  iIntros (?) "PROPH ?". iInv uniqN as (S) ">●S".
  set I := dom (S 𝔄).
  iMod (proph_intro 𝔄 I with "PROPH") as (ξi NIn) "ξ"; [by solve_ndisj|].
  set ξ := PrVar 𝔄 ξi. set S' := add_line ξ 1 vπ d S.
  move: NIn=> /not_elem_of_dom ?.
  iMod (own_update _ _ (● S' ⋅ ◯ line ξ 1 vπ d) with "●S") as "[? Vo2]".
  { by apply auth_update_alloc,
      discrete_fun_insert_local_update, alloc_singleton_local_update. }
  iModIntro. iSplitR "Vo2 ξ"; [by iExists S'|]. iModIntro. iExists ξi.
  iDestruct (vo_vo2 with "Vo2") as "[$?]". iLeft. iFrame.
Qed.

Lemma uniq_strip_later ξ vπ d vπ' d' :
  ▷ .VO[ξ] vπ d -∗ ▷ .PC[ξ] vπ' d' -∗
    ◇ (⌜vπ = vπ'⌝ ∗ ⌜d = d'⌝ ∗ .VO[ξ] vπ d ∗ .PC[ξ] vπ' d').
Proof.
  iIntros ">Vo [>[Vo' ?]|[>(%&%& Vo2) _]]";
  [|by iDestruct (own_uniq_agree with "Vo Vo2") as %[? _]].
  iDestruct (own_uniq_agree with "Vo Vo'") as %[_[->->]]. iModIntro.
  do 2 (iSplit; [done|]). iSplitL "Vo"; [done|]. iLeft. by iSplitL "Vo'".
Qed.

Lemma uniq_agree ξ vπ d vπ' d' :
  .VO[ξ] vπ d -∗ .PC[ξ] vπ' d' -∗ ⌜vπ = vπ' ∧ d = d'⌝.
Proof.
  iIntros "Vo Pc". by iDestruct (vo_pc with "Vo Pc") as (->->) "?".
Qed.

Lemma uniq_proph_tok ξ vπ d vπ' d' :
  .VO[ξ] vπ d -∗ .PC[ξ] vπ' d' -∗ .VO[ξ] vπ d ∗ 1:[ξ] ∗ (1:[ξ] -∗ .PC[ξ] vπ' d').
Proof.
  iIntros "Vo Pc". iDestruct (vo_pc with "Vo Pc") as (->->) "[Vo2 $]".
  iDestruct (vo_vo2 with "Vo2") as "[$?]". iIntros "?". iLeft. iFrame.
Qed.

Lemma uniq_update ξ vπ'' d'' vπ d vπ' d' E : ↑uniqN ⊆ E →
  uniq_ctx -∗ .VO[ξ] vπ d -∗ .PC[ξ] vπ' d' ={E}=∗ .VO[ξ] vπ'' d'' ∗ .PC[ξ] vπ'' d''.
Proof.
  iIntros (?) "? Vo Pc". iDestruct (vo_pc with "Vo Pc") as (->->) "[Vo2 ξ]".
  iInv uniqN as (S) ">●S". set S' := add_line ξ 1 vπ'' d'' S.
  iMod (own_update_2 _ _ _ (● S' ⋅ ◯ line ξ 1 vπ'' d'') with "●S Vo2") as "[? Vo2]".
  { apply auth_update, discrete_fun_singleton_local_update_any,
    singleton_local_update_any => ? _. by apply exclusive_local_update. }
  iModIntro. iSplitR "Vo2 ξ"; [by iExists S'|]. iModIntro.
  iDestruct (vo_vo2 with "Vo2") as "[$?]". iLeft. iFrame.
Qed.

Lemma uniq_resolve ξ vπ d vπ' d' E : ↑prophN ⊆ E →
  proph_ctx -∗ .VO[ξ] (const vπ) d -∗ .PC[ξ] (const vπ') d' ={E}=∗
    ⟨π, π ξ = vπ⟩ ∗ (∀ d'', .PC[ξ] (const vπ) d'').
Proof.
  iIntros (?) "PROPH Vo Pc". iDestruct (vo_pc with "Vo Pc") as (Eq <-) "[? ξ]".
  rewrite const_inj in Eq. subst.
  iMod (proph_resolve _ _ (const vπ') _ 1 with "PROPH ξ []") as "[#? _]"; [ done.. |].
  iModIntro. iSplitR; [done|]. iIntros. iRight. iSplitL; [by iExists (const vπ'), d|].
  by iApply proph_eqz_obs.
Qed.

Lemma uniq_preresolve ξ ζl uπ q vπ d vπ'' d'' E : ↑prophN ⊆ E → uπ ./ ζl →
  proph_ctx -∗ .VO[ξ] vπ d -∗ .PC[ξ] vπ'' d'' -∗ q:+[ζl] ={E}=∗
    ⟨π, π ξ = uπ π⟩ ∗ q:+[ζl] ∗ (∀vπ' d', uπ :== vπ' -∗ .PC[ξ] vπ' d').
Proof.
  iIntros (??) "PROPH Vo Pc ζl". iDestruct (vo_pc with "Vo Pc") as (<-<-) "[? ξ]".
  iMod (proph_resolve with "PROPH ξ ζl") as "[#Obs $]"; [done|done|].
  iModIntro. iSplitR; [done|]. iIntros (??) "Eqz". iRight.
  iSplitR "Eqz"; [by iExists vπ, d|].
  by iDestruct (proph_eqz_modify with "Obs Eqz") as "?".
Qed.

Lemma proph_ctrl_eqz ξ vπ d : proph_ctx -∗ .PC[ξ] vπ d -∗ (.$ ξ) :== vπ.
Proof. iIntros "#? [[_ ?]|[_ ?]]"; by [iApply proph_eqz_token|]. Qed.
End lemmas.

Global Opaque uniq_ctx val_obs proph_ctrl.
