Import EqNotations.
From stdpp Require Import strings.
From iris.algebra Require Import auth cmra functions csum frac agree.
From iris.bi Require Import fractional.
From iris.proofmode Require Import proofmode.
From iris.base_logic Require Import invariants.
From lrust.util Require Import basic fancy_lists vector discrete_fun.
From lrust.prophecy Require Export syn_type.

Implicit Type (𝔄: syn_type) (ξ ζ: proph_var) (ξl ζl: list proph_var).

(** * Prophecy assignments *)

Definition proph_asn := ∀ (𝔄: syn_type) (i: positive), 𝔄.
Notation proph A := (proph_asn → A).

Implicit Type (π: proph_asn).

Global Instance proph_asn_inhabited: Inhabited proph_asn.
Proof. apply populate=>??. apply inhabitant. Qed.

Global Instance proph_asn_equiv: Equiv proph_asn :=
  fun x x0 => (∀ 𝔄 i, x 𝔄 i = x0 𝔄 i).

Global Instance proph_equiv A : Equiv A → Equiv (proph A) :=
  fun x => pointwise_relation _ (x).

Global Instance proph_equiv_equivalence `{Equiv A} : Equivalence (@equiv A _) → Equivalence (@equiv (proph A) _).
Proof. by apply Equivalence.pointwise_equivalence. Qed.

(** ** Projections *)

Definition proj_syn_type 𝔄 n : syn_type :=
  match 𝔄 with
  | vecₛ 𝔄₀ n' => if decide (n < n') then 𝔄₀ else ()%ST
  | prodₛ 𝔄₀ 𝔄₁ =>
      match n with
      | 0%nat => 𝔄₀
      | 1%nat => 𝔄₁
      | _ => ()%ST
      end
  | xprodₛ 𝔄l =>
      match decide (n < length 𝔄l) with
      | left H => 𝔄l !!ₗ (Fin.of_nat_lt H)
      | right _ => ()%ST
      end
  | _ => ()%ST
  end.

Definition get_proj {𝔄} : ∀ n, 𝔄 → proj_syn_type 𝔄 n :=
  match 𝔄 return ∀ n, 𝔄 → proj_syn_type 𝔄 n with
  | vecₛ 𝔄₀ n' => λ n x,
      match decide (n < n') as d return if d return syn_type then _ else ()%ST with
      | left H => x !!! Fin.of_nat_lt H
      | _ => ()
      end
  | prodₛ 𝔄₀ 𝔄₁ => λ n x,
      match n return match n return syn_type with 0%nat => _ | 1%nat => _ | _ => ()%ST end with
      | 0%nat => x.1
      | 1%nat => x.2
      | _ => ()
      end
  | xprodₛ 𝔄l => λ n x,
    match decide (n < length 𝔄l) as d return if d return syn_type then _ else ()%ST with
    | left H => plookup x _
    | _ => ()
    end
  | _ => λ _ _, ()
  end.

Local Definition upd_proj {𝔄} : ∀ n, proj_syn_type 𝔄 n → 𝔄 → 𝔄 :=
  match 𝔄 return ∀ n, proj_syn_type 𝔄 n → 𝔄 → 𝔄 with
  | vecₛ 𝔄₀ n' => λ n,
      match decide (n < n') as d return (if d then 𝔄₀ else ()%ST) → vec 𝔄₀ n' → vec 𝔄₀ n' with
      | left H => vinsert (Fin.of_nat_lt H)
      | _ => λ _, id
      end
  | prodₛ 𝔄₀ 𝔄₁ => λ n,
      match n return match n return syn_type with 0%nat => _ | 1%nat => _ | _ => ()%ST end → 𝔄₀ * 𝔄₁ → 𝔄₀ * 𝔄₁ with
      | 0%nat => λ x y, (x, y.2)
      | 1%nat => λ x y, (y.1, x)
      | _ => λ _, id
      end
  | xprodₛ 𝔄l => λ n,
    match decide (n < length 𝔄l) as d return match d with left H => 𝔄l !!ₗ nat_to_fin H | _ => ()%ST end → xprodₛ 𝔄l → xprodₛ 𝔄l with
    | left H => λ x y, pbyidx (λ n', match decide (Fin.of_nat_lt H = n') with left eq => rew [λ n', 𝔄l !!ₗ n']eq in x | _ => plookup y n' end)
    | _ => λ _, id
    end
  | _ => λ _ _, id
  end.

Local Lemma get_upd_proj {𝔄} n x (y: 𝔄): get_proj n (upd_proj n x y) = x.
Proof.
  destruct 𝔄; try by destruct x.
  - revert x. simpl. destruct decide=>x; [|by destruct x]. apply vlookup_insert.
  - destruct n as [|[|]]=>//. by destruct x.
  - revert x. simpl. destruct decide=>x; [|by destruct x]. rewrite pbyidx_plookup.
    by rewrite /= decide_True_pi.
Qed.

Local Lemma get_upd_proj_ne {𝔄} n n' x (y:𝔄):
  n ≠ n' → get_proj n (upd_proj n' x y) = get_proj n y.
Proof.
  destruct 𝔄; try by destruct x.
  - revert x. simpl. destruct (decide (n < _))=>//. destruct decide=>// ? Hnn'. apply vlookup_insert_ne.
    contradict Hnn'. rewrite -(fin_to_nat_to_fin n n0) -Hnn' fin_to_nat_to_fin //.
  - destruct n as [|[|]], n' as [|[|]]=>//.
  - revert x. simpl. destruct decide, decide=>// x. rewrite pbyidx_plookup. destruct decide as [eq|]=>// Hnn'.
    contradiction Hnn'. rewrite -(fin_to_nat_to_fin n (length l)) -eq fin_to_nat_to_fin //.
Qed.

(** * Prophecy variables *)

Local Fixpoint pv_id ξ: positive :=
  match ξ with
  | Ident _ id => id
  | Proj ξ _ => pv_id ξ
  end.

Fixpoint pv_ty ξ: syn_type :=
  match ξ with
  | Ident 𝔄 _ => 𝔄
  | Proj ζ n => proj_syn_type (pv_ty ζ) n
  end.

Fixpoint get ξ π: pv_ty ξ :=
  match ξ with
  | Ident 𝔄 i => π 𝔄 i
  | Proj ζ n => get_proj n (get ζ π)
  end.

Definition read_proph ξ {𝔄}: proph 𝔄 :=
  match decide (pv_ty ξ = 𝔄) with
  | left EQ => rew [λ 𝔄, proph 𝔄] EQ in (get ξ)
  | _ => inhabitant
  end.

Lemma read_proph_get_proj 𝔄 ξ n:
  pv_ty ξ = 𝔄 →
  read_proph (Proj ξ n) = get_proj n ∘ read_proph ξ (𝔄:=𝔄).
Proof. intros <-. by rewrite /read_proph !decide_True_pi /=. Qed.

Lemma read_proph_fst {𝔄 𝔅} ξ:
  pv_ty ξ = (𝔄 * 𝔅)%ST →
  read_proph (Proj ξ 0) = fst ∘ read_proph ξ (𝔄:=𝔄 * 𝔅).
Proof. apply (read_proph_get_proj (𝔄*𝔅) ξ 0). Qed.

Lemma read_proph_snd {𝔄 𝔅} ξ:
  pv_ty ξ = (𝔄 * 𝔅)%ST →
  read_proph (Proj ξ 1) = snd ∘ read_proph ξ (𝔄:=𝔄 * 𝔅).
Proof. apply (read_proph_get_proj (𝔄*𝔅) ξ 1). Qed.

Lemma read_proph_vlookup 𝔄 n ξ (i: fin n):
  pv_ty ξ = vecₛ 𝔄 n →
  read_proph (Proj ξ i) = lookup_total i ∘ read_proph ξ (𝔄:=vecₛ 𝔄 n).
Proof.
  move=> Eqtyξ. move:(read_proph_get_proj (vecₛ 𝔄 n) ξ i Eqtyξ).
  rewrite /read_proph /= /compose. generalize (get ξ). rewrite Eqtyξ /= =>p.
  rewrite (decide_True_pi (fin_to_nat_lt i)) nat_to_fin_to_nat !(decide_True_pi eq_refl) //.
Qed.

Lemma read_proph_plookup 𝔄l ξ (i: fin (length 𝔄l)):
  pv_ty ξ = xprodₛ 𝔄l →
  read_proph (Proj ξ i) = λ π, plookup (read_proph ξ (𝔄:=xprodₛ 𝔄l) π) i.
Proof.
  move=> Eqtyξ. move:(read_proph_get_proj (xprodₛ 𝔄l) ξ i Eqtyξ).
  rewrite /read_proph /= /compose. generalize (get ξ). rewrite Eqtyξ /= =>p.
  rewrite (decide_True_pi (fin_to_nat_lt i)) nat_to_fin_to_nat !(decide_True_pi eq_refl) //.
Qed.

Global Instance read_proph_proper {𝔄} ξ:
  Proper ((≡) ==> (=)) (@read_proph ξ 𝔄).
Proof.
  intros π1 π2 Hπ. unfold read_proph. destruct decide=>//. subst. simpl.
  by induction ξ as [|ξ IH n]; [apply Hπ|rewrite /= IH].
Qed.

Inductive proph_var_independent: proph_var → proph_var → Prop :=
| proph_var_independent_Ident 𝔄 i 𝔄' i': (𝔄, i) ≠ (𝔄', i') →
  proph_var_independent (Ident 𝔄 i) (Ident 𝔄' i')
| proph_var_independent_Proj_ne ξ n n': n ≠ n' →
  proph_var_independent (Proj ξ n) (Proj ξ n')
| proph_var_independent_Proj_l ξ ξ' n:
  proph_var_independent ξ ξ' →
  proph_var_independent (Proj ξ n) ξ'
| proph_var_independent_Proj_r ξ ξ' n:
  proph_var_independent ξ ξ' →
  proph_var_independent ξ (Proj ξ' n).

Lemma pv_id_independent ξ ζ:
  pv_id ξ ≠ pv_id ζ → proph_var_independent ξ ζ.
Proof.
  intros Hξζ. induction ξ as [? i|ξ IHξ ?]; [induction ζ as [? j|ζ IHζ ?]|].
  - constructor. congruence.
  - constructor. by apply IHζ.
  - constructor. by apply IHξ.
Qed.

Lemma pv_proj_neq_self ξ n: ξ ≠ Proj ξ n.
Proof. induction ξ; congruence. Qed.

Inductive proph_var_proj (ξ: proph_var): proph_var → Prop :=
| proph_var_proj_refl: proph_var_proj ξ ξ
| proph_var_proj_Proj_r n ζ: proph_var_proj ξ ζ → proph_var_proj ξ (Proj ζ n).

Lemma proph_var_proj_Proj_l ξ ζ n: proph_var_proj (Proj ξ n) ζ → proph_var_proj ξ ζ.
Proof. induction 1; auto using proph_var_proj_refl, proph_var_proj_Proj_r. Qed.

Hint Resolve proph_var_proj_refl proph_var_proj_Proj_r : core.

Lemma proph_var_proj_Proj_not ξ n: ¬proph_var_proj (Proj ξ n) ξ.
Proof.
  revert n. induction ξ as [|ξ IH n']; inversion 1; subst.
  - by eapply pv_proj_neq_self.
  - by eapply IH, proph_var_proj_Proj_l.
Qed.

Lemma proph_var_independent_proj_not ξ ζ:
  proph_var_independent ξ ζ → proph_var_proj ξ ζ ∨ proph_var_proj ζ ξ → False.
Proof.
  induction 1 as [| |???? IH|???? IH].
  - destruct 1 as [Hp|Hp]; inversion Hp; congruence.
  - destruct 1 as [Hp|Hp]; inversion Hp=>//; subst; by eapply proph_var_proj_Proj_not.
  - contradict IH. destruct IH as [IH|IH]; [|inversion IH]; eauto using proph_var_proj_Proj_l.
  - contradict IH. destruct IH as [IH|IH]; [inversion IH|]; eauto using proph_var_proj_Proj_l.
Qed.

(** * Prophecy Dependency *)

Local Definition proph_asn_eqv ξl π π' := ∀ξ, ξ ∈ ξl → get ξ π = get ξ π'.
Local Notation "π .≡{ ξl }≡ π'" := (proph_asn_eqv ξl π π')
  (at level 70, format "π  .≡{ ξl }≡  π'").

Definition proph_dep {A} (vπ: proph A) (ξl: list proph_var) :=
  ∀π π', π .≡{ξl}≡ π' → vπ π = vπ π'.
Notation "vπ ./ ξl" := (proph_dep vπ ξl) (at level 70, format "vπ  ./  ξl").

(** ** Lemmas *)

Lemma proph_dep_read_proph 𝔄 ξ : read_proph (𝔄:=𝔄) ξ ./ [ξ].
Proof. move=> ?? Eqv. unfold read_proph. destruct decide as [<-|]=>//=. apply Eqv. constructor. Qed.

Lemma proph_dep_constr {A B} (f: A → B) vπ ξl : vπ ./ ξl → f ∘ vπ ./ ξl.
Proof. move=> Dep ?? /Dep ?. by apply (f_equal f). Qed.

Local Lemma proph_dep_mono {A} ξl ζl (vπ: proph A) :
  ξl ⊆ ζl → vπ ./ ξl → vπ ./ ζl.
Proof. move=> In Dep ?? Eqv. apply Dep => ??. by apply Eqv, In. Qed.

Lemma proph_dep_constr2 {A B C} (f: A → B → C) vπ wπ ξl ζl :
  vπ ./ ξl → wπ ./ ζl → f ∘ vπ ⊛ wπ ./ ξl ++ ζl.
Proof.
  move=> Dep Dep' ?? Eqv.
  eapply proph_dep_mono, (.$ Eqv) in Dep, Dep'; [|set_solver..]=>/=. by f_equal.
Qed.

Lemma proph_dep_constr3 {A B C D} (f: A → B → C → D) uπ vπ wπ ξl₀ ξl₁ ξl₂ :
  uπ ./ ξl₀ → vπ ./ ξl₁ → wπ ./ ξl₂ → f ∘ uπ ⊛ vπ ⊛ wπ ./ ξl₀ ++ ξl₁ ++ ξl₂.
Proof.
  move=> Dep₀ Dep₁ Dep₂ ?? Eqv.
  eapply proph_dep_mono, (.$ Eqv) in Dep₀, Dep₁, Dep₂; [|set_solver..]=>/=. by f_equal.
Qed.

Lemma proph_dep_destr {A B} f `{!@Inj A B (=) (=) f} vπ ξl :
  f ∘ vπ ./ ξl → vπ ./ ξl.
Proof. by move=> Dep ?? /Dep/(inj f) ?. Qed.

Lemma proph_dep_destr2 {A B C} f `{!@Inj2 A B C (=) (=) (=) f} vπ wπ ξl :
  f ∘ vπ ⊛ wπ ./ ξl → vπ ./ ξl ∧ wπ ./ ξl.
Proof.
  move=> Dep. split; move=> ?? /Dep Eq; apply (inj2 f) in Eq; tauto.
Qed.

Lemma proph_dep_destr3 {A B C D} f `{!@Inj3 A B C D (=) (=) (=) (=) f} uπ vπ wπ ξl :
  f ∘ uπ ⊛ vπ ⊛ wπ ./ ξl → uπ ./ ξl ∧ vπ ./ ξl ∧ wπ ./ ξl.
Proof.
  move=> Dep. split; [|split]; move=> ?? /Dep/= Eq; apply (inj3 f) in Eq; tauto.
Qed.

Lemma proph_dep_singleton {A} (vπ: proph A) :
  (∀ u v : A, u = v) → vπ ./ [].
Proof. by intros ????. Qed.

Lemma proph_dep_eq {A} (vπ wπ: proph A) ξl :
  vπ ./ ξl → vπ = wπ → wπ ./ ξl.
Proof. by move=> ?<-. Qed.

Lemma proph_dep_prod {A B} ξl ζl (vπ: proph (A * B)) :
  fst ∘ vπ ./ ξl → snd ∘ vπ ./ ζl → vπ ./ ξl ++ ζl.
Proof.
  move=> ??. rewrite (surjective_pairing_fun vπ). by apply proph_dep_constr2.
Qed.

Lemma proph_dep_list_prod {A B} ξl ζl (f: proph (list (A * B))) :
  map fst ∘ f ./ ξl → map snd ∘ f ./ ζl → f ./ ξl ++ ζl.
Proof. move=> ??. rewrite -(zip_fst_snd_fun f). by apply proph_dep_constr2. Qed.

Lemma proph_dep_vec_S {A n} ξl ζl (vπ: proph (vec A (S n))) :
  vhd ∘ vπ ./ ξl → vtl ∘ vπ ./ ζl → vπ ./ ξl ++ ζl.
Proof.
  move=> ??. rewrite (surjective_vcons_fun vπ). by apply proph_dep_constr2.
Qed.

Lemma proph_dep_vinsert {A n} (vπl: vec (proph A) n) i wπ ξ ζl ζl' :
  vapply (vtake i vπl) ./ ζl → wπ ./ [ξ] → vapply (vdrop' i vπl) ./ ζl' →
  vapply (vinsert i wπ vπl) ./ ζl ++ ξ :: ζl'.
Proof.
  move=> ???. rewrite vapply_insert_backmid.
  have ->: ξ :: ζl' = [ξ] ++ ζl' by done. by apply proph_dep_constr3.
Qed.

(** * Prophecy Log *)

Record proph_log_item :=
  ProphLogItem { pli_pv: proph_var; pli_val: proph (pv_ty pli_pv) }.
Local Notation ".{ ξ := vπ }" := (ProphLogItem ξ vπ)
  (at level 1, format ".{ ξ  :=  vπ }").

Local Definition proph_log := list proph_log_item.

Local Definition res (L: proph_log) := pli_pv <$> L.

Local Definition proph_asn_eqv_out ζl π π' :=
  ∀ξ, (∀ ζ, ζ ∈ ζl → proph_var_independent ξ ζ) → get ξ π = get ξ π'.
Local Notation "π .≡~{ ξl }≡ π'" := (proph_asn_eqv_out ξl π π')
  (at level 70, format "π  .≡~{ ξl }≡  π'").
Local Definition proph_dep_out {A} (vπ: proph A) ξl :=
  ∀ π π', π .≡~{ ξl }≡ π' → vπ π = vπ π'.
Local Notation "vπ ./~ ξl" := (proph_dep_out vπ ξl)
  (at level 70, format "vπ  ./~  ξl").

Local Fixpoint proph_log_ok L :=
  match L with
  | [] => True
  | .{ξ := vπ} :: L' => (∀ ζ, ζ ∈ res L' → proph_var_independent ξ ζ) ∧ vπ ./~ res L ∧ proph_log_ok L'
  end.
Local Notation ".✓ L" := (proph_log_ok L) (at level 20, format ".✓  L").

Local Definition proph_sat π L := Forall (λ pli, get pli.(pli_pv) π = pli.(pli_val) π) L.
Local Notation "π ◁ L" := (proph_sat π L) (at level 70, format "π  ◁  L").

(** ** Updating prophecy assignments. *)

Local Fixpoint proph_upd ξ : proph (pv_ty ξ) → proph_asn → proph_asn :=
  match ξ with
  | Ident 𝔄 i => λ vπ π 𝔄' i', match decide (𝔄 = 𝔄' ∧ i = i') with left (conj eq _) => rew eq in (vπ π) | _ => π 𝔄' i' end
  | Proj ζ n => λ vπ, proph_upd ζ (λ π, upd_proj n (vπ π) (get ζ π))
  end.

Local Notation ":<[ ξ := vπ ]>" := (proph_upd ξ vπ)
  (at level 5, format ":<[ ξ  :=  vπ ]>").

Local Lemma get_proph_upd π ξ vπ : get ξ (:<[ξ := vπ]> π) = vπ π.
Proof.
  induction ξ as [s i|ξ IH n].
  - rewrite /= decide_True_pi; first done. intros [??].
    by rewrite (proof_irrel e (eq_refl s)).
  - simpl. by rewrite IH get_upd_proj.
Qed.

Local Lemma get_proph_upd_independent ξ ζ π vπ :
  proph_var_independent ξ ζ → get ξ (:<[ζ := vπ]> π) = get ξ π.
Proof.
  intros Hξζ. induction Hξζ as [|ξ n n' Hnn'|ξ ξ' n Hξξ' IH|ξ ξ' n Hξξ' IH]=>/=.
  - destruct decide as [[]|_]; [congruence|done].
  - rewrite get_proph_upd get_upd_proj_ne //.
  - by rewrite IH.
  - apply IH.
Qed.

Local Fixpoint proph_modify π L :=
  match L with
  | [] => π
  | .{ξ := vπ} :: L' => proph_modify (:<[ξ := vπ]> π) L'
  end.
Local Notation "π ! L" := (proph_modify π L) (at level 30, format "π  !  L").

Local Lemma proph_modify_eqv L : ∀π, π ! L .≡~{res L}≡ π.
Proof.
  elim L=>/= [|[??]? IH]; [done|] => π ζ  Hζ. rewrite IH.
  - apply get_proph_upd_independent, Hζ, elem_of_cons. auto.
  - intros ξ Hξ. apply Hζ, elem_of_cons. auto.
Qed.

(** ** Satisfiability *)

Local Lemma proph_ok_modify_sat L : .✓ L → ∀π, π ! L ◁ L.
Proof.
  rewrite /proph_sat. elim: L=>/= [|[ξ vπ] L' IH]; [done|]. move=> [?[? /IH ?]]?.
  apply Forall_cons=>/=. split; [|done]. rewrite proph_modify_eqv; [|done].
  rewrite get_proph_upd. set L := .{ξ := vπ} :: L'.
  have Dep': vπ ./~ res L by done. symmetry. apply Dep', (proph_modify_eqv L).
Qed.

Local Lemma proph_ok_sat L : .✓ L → ∃π, π ◁ L.
Proof. exists (inhabitant ! L). by apply proph_ok_modify_sat. Qed.

(** * Prophecy Camera *)

Local Definition proph_itemR ξ :=
  optionR (csumR fracR (agreeR (leibnizO (proph (pv_ty ξ))))).
Local Definition proph_smryUR := discrete_funUR proph_itemR.
Definition prophUR: ucmra := authUR proph_smryUR.

Local Definition aitem {ξ} vπ : proph_itemR ξ := Some (Cinr (to_agree vπ)).
Local Definition fitem {ξ} (q: Qp) : proph_itemR ξ := Some (Cinl q).
Local Definition line ξ it : proph_smryUR := .{[ξ := it]}.
Local Definition add_line ξ it (S: proph_smryUR) : proph_smryUR := .<[ξ := it]> S.

Definition prophΣ: gFunctors := #[GFunctor prophUR].
Class prophPreG Σ := ProphPreG { proph_preG_inG :: inG Σ prophUR }.
Class prophG Σ := ProphG { proph_inG :: prophPreG Σ; proph_name: gname }.
Global Instance subG_prophPreG Σ : subG prophΣ Σ → prophPreG Σ.
Proof. solve_inG. Qed.

Definition prophN: namespace := nroot .@ "proph".

(** * Iris Propositions *)

Local Definition proph_sim (S: proph_smryUR) (L: proph_log) :=
  ∀ξ vπ, S ξ ≡ aitem vπ ↔ .{ξ := vπ} ∈ L.
Local Notation "S :~ L" := (proph_sim S L) (at level 70, format "S  :~  L").

Section defs.
Context `{!invGS Σ, !prophG Σ}.

(** Prophecy Context *)
Local Definition proph_inv: iProp Σ :=
  ∃S, ⌜∃L, .✓ L ∧ S :~ L⌝ ∗
      ⌜∀ ξ ζ, ξ ≠ ζ → S ξ ≠ None → S ζ ≠ None → proph_var_independent ξ ζ⌝ ∗
      ⌜∃ m, ∀ ξ, S ξ ≠ None → (pv_id ξ < m)%positive⌝ ∗
      own proph_name (● S).
Definition proph_ctx: iProp Σ := inv prophN proph_inv.

(** Prophecy Token *)
Definition proph_tok ξ (q: Qp) : iProp Σ :=
  own proph_name (◯ line ξ (fitem q)).

(** Prophecy Observation *)
Local Definition proph_atom pli : iProp Σ :=
  own proph_name (◯ line pli.(pli_pv) (aitem pli.(pli_val))).
Definition proph_obs (φπ: proph Prop) : iProp Σ :=
  ∃L, ⌜∀π, π ◁ L → φπ π⌝ ∗ [∗ list] pli ∈ L, proph_atom pli.
End defs.

Notation "q :[ ξ ]" := (proph_tok ξ q)
  (at level 2, left associativity, format "q :[ ξ ]") : bi_scope.
Notation "q :+[ ξl ]" := ([∗ list] ξ ∈ ξl, q:[ξ])%I
  (at level 2, left associativity, format "q :+[ ξl ]") : bi_scope.
Notation ".⟨ φπ ⟩" := (proph_obs φπ%type%stdpp)
  (at level 1, format ".⟨ φπ ⟩") : bi_scope.
Notation "⟨ π , φ ⟩" := (proph_obs (λ π, φ%type%stdpp))
  (at level 1, format "⟨ π ,  φ ⟩") : bi_scope.

(** * Iris Lemmas *)

Section proph.
Context `{!invGS Σ, !prophG Σ}.

(** Instances *)

Global Instance proph_ctx_persistent: Persistent proph_ctx := _.

Global Instance proph_tok_timeless q ξ : Timeless q:[ξ] := _.
Global Instance proph_tok_fractional ξ : Fractional (λ q, q:[ξ]%I).
Proof.
  move=> ??. by rewrite -own_op -auth_frag_op discrete_fun_singleton_op -Some_op -Cinl_op.
Qed.
Global Instance proph_tok_as_fractional q ξ : AsFractional q:[ξ] (λ q, q:[ξ]%I) q.
Proof. split; by [|apply _]. Qed.
Global Instance frame_proph_tok p ξ q1 q2 q :
  FrameFractionalQp q1 q2 q →
  Frame p q1:[ξ] q2:[ξ] q:[ξ] | 5.
Proof. apply: frame_fractional. Qed.

Global Instance proph_toks_as_fractional q ξl : AsFractional q:+[ξl] (λ q, q:+[ξl]%I) q.
Proof. split; by [|apply _]. Qed.
Global Instance frame_proph_toks p ξl q1 q2 q :
  FrameFractionalQp q1 q2 q →
  Frame p q1:+[ξl] q2:+[ξl] q:+[ξl] | 5.
Proof. intro. apply: (frame_fractional (λ q, q:+[ξl]%I)). Qed.

Global Instance proph_obs_persistent φπ : Persistent .⟨φπ⟩ := _.
Global Instance proph_obs_timeless φπ : Timeless .⟨φπ⟩ := _.
Global Instance proph_obs_proper :
  Proper (pointwise_relation _ (↔) ==> (⊣⊢)) proph_obs.
Proof.
  move=> ?? Iff. rewrite /proph_obs. do 4 f_equiv. apply forall_proper=> ?.
  by rewrite Iff.
Qed.
Global Instance proph_obs_mono :
  Proper (pointwise_relation _ impl ==> (⊢)) proph_obs.
Proof.
  move=> ?? Imp. rewrite /proph_obs. do 4 f_equiv. move=> Imp' ??. by apply Imp, Imp'.
Qed.

(** Manipulating Tokens *)

Lemma proph_tok_singleton ξ q : q:[ξ] ⊣⊢ q:+[[ξ]].
Proof. by rewrite/= right_id. Qed.

Lemma proph_tok_combine ξl ζl q q' :
  q:+[ξl] -∗ q':+[ζl] -∗
    ∃q'', q'':+[ξl ++ ζl] ∗ (q'':+[ξl ++ ζl] -∗ q:+[ξl] ∗ q':+[ζl]).
Proof.
  case (Qp.lower_bound q q')=> [q''[?[?[->->]]]]. iIntros "[ξl ξl'][ζl ζl']".
  iExists q''. iFrame "ξl ζl". iIntros "[ξl ζl]".
  iSplitL "ξl ξl'"; iApply fractional_split; iFrame.
Qed.

(** Initialization *)

Lemma proph_init `{!prophPreG Σ} E :
  ↑prophN ⊆ E → ⊢ |={E}=> ∃_: prophG Σ, proph_ctx.
Proof.
  move=> ?. iMod (own_alloc (● ε)) as (γ) "●ε"; [by apply auth_auth_valid|].
  set IProphG := ProphG Σ _ γ. iExists IProphG.
  iMod (inv_alloc _ _ proph_inv with "[●ε]") as "?"; [|done]. iModIntro.
  iExists ε. iFrame "●ε". iPureIntro. split; [| split].
  - exists []. split; [done|]=> ??. rewrite elem_of_nil. split=> Hyp; inversion Hyp.
  - move => ???[] //.
  - exists xH. move => ?[] //.
Qed.

(** Taking 𝔄 Fresh Prophecy Variable *)

Lemma proph_intro 𝔄 E : ↑prophN ⊆ E → proph_ctx ={E}=∗ ∃ξ, ⌜pv_ty ξ = 𝔄⌝ ∗ 1:[ξ].
Proof.
  iIntros (?) "?". iInv prophN as (S) ">((%L &%& %Sim) & %Hind & (%i & %Hi) & ●S)".
  set ξ := Ident 𝔄 i. set S' := add_line ξ (fitem 1) S.
  assert (S ξ = None) as HS.
  { specialize (Hi ξ). destruct (S ξ); [|done]. naive_solver lia. }
  iMod (own_update _ _ (● S' ⋅ ◯ line ξ (fitem 1)) with "●S") as "[●S' ?]".
  { apply auth_update_alloc, discrete_fun_insert_local_update. rewrite HS.
    by apply alloc_option_local_update. }
  iModIntro. iSplitL "●S'"; last first. { by iModIntro; iExists ξ; iFrame. }
  iModIntro. iExists S'. iFrame "●S'". iPureIntro. split;[|split].
  - exists L. split; [done|]. move=>ζ ?. rewrite /S' /add_line /discrete_fun_insert -Sim /=.
    case (decide (ξ = ζ))=> [?|?]; [|done]. subst=>/=. rewrite HS. split=>EQv; [|inversion EQv].
    inversion EQv as [?? EQv'|]. inversion EQv'.
  - intros ξ' ζ'.
    destruct (decide (ξ = ξ')) as [<-|], (decide (ξ = ζ')) as [<-|].
    + done.
    + rewrite /S' /add_line (discrete_fun_lookup_insert_ne _ ξ ζ') // => _ _ /Hi Hζ'.
      apply pv_id_independent => /=. lia.
    + rewrite /S' /add_line (discrete_fun_lookup_insert_ne _ ξ ξ') // => _ /Hi Hζ' _.
      apply pv_id_independent => /=. lia.
    + rewrite /S' /add_line !discrete_fun_lookup_insert_ne //. apply Hind.
  - exists (Pos.succ i)=>ζ. unfold S', add_line.
    destruct (decide (ξ = ζ)) as [<-|?]; [simpl; lia|].
    rewrite discrete_fun_lookup_insert_ne // => /Hi. lia.
Qed.

(** Prophecy Resolution *)

Local Lemma proph_tok_out S L ξ q :
  S :~ L → own proph_name (● S) -∗ q:[ξ] -∗ ⌜ξ ∉ res L⌝.
Proof.
  move=> Sim. iIntros "●S ξ".
  iDestruct (own_valid_2 with "●S ξ") as %ValBoth. iPureIntro.
  move=> /(elem_of_list_fmap_2 pli_pv) [[ζ ?][? /Sim Eqv]]. simpl in *.
  subst. move: ValBoth=> /auth_both_valid_discrete [Inc _].
  move/(discrete_fun_included_spec_1 _ _ ζ) in Inc.
  rewrite /line discrete_fun_lookup_singleton /= Eqv Some_csum_included in Inc. naive_solver.
Qed.

Local Lemma proph_tok_ne ξ ζ q : 1:[ξ] -∗ q:[ζ] -∗ ⌜ξ ≠ ζ⌝.
Proof.
  iIntros "ξ ζ". iDestruct (own_valid_2 with "ξ ζ") as %ValBoth.
  iPureIntro=> ?. subst. move: ValBoth.
  rewrite -auth_frag_op auth_frag_valid discrete_fun_singleton_op
    discrete_fun_singleton_valid -Some_op -Cinl_op.
  apply exclusive_l, _.
Qed.

Lemma proph_resolve E ξ (vπ: proph (pv_ty ξ)) ζl q : ↑prophN ⊆ E → vπ ./ ζl →
  proph_ctx -∗ 1:[ξ] -∗ q:+[ζl] ={E}=∗ ⟨π, read_proph ξ π = vπ π⟩ ∗ q:+[ζl].
Proof.
  iIntros (? Dep) "? ξ ζl". iInv prophN as (S) ">((%L & % & %Sim) & %Hind & %Hm & ●S)".
  iDestruct (proph_tok_out with "●S ξ") as %Outξ; [done|].
  set L' := .{ξ := vπ} :: L.
  destruct (S ξ) eqn:EqSξ; last first.
  { iDestruct (own_valid_2 with "●S ξ") as %[Inc _]%auth_both_valid_discrete.
    apply (discrete_fun_included_spec_1 _ _ ξ) in Inc.
    rewrite /line discrete_fun_lookup_singleton EqSξ in Inc.
    destruct Inc as [[] Inc]; inversion Inc. }
  iAssert ⌜∀ ξ ζ, ξ ∈ res L' → ζ ∈ ζl → proph_var_independent ζ ξ⌝%I as %Outζl.
  { iIntros (? ζ In Inζ). iDestruct (big_sepL_elem_of with "ζl") as "ζ"; [apply Inζ|].
    iDestruct (proph_tok_ne with "ξ ζ") as %?.
    iDestruct (proph_tok_out with "●S ζ") as %?; [done|].
    iDestruct (own_valid_2 with "●S ζ") as %[Inc _]%auth_both_valid_discrete.
    apply (discrete_fun_included_spec_1 _ _ ζ) in Inc.
    rewrite /line discrete_fun_lookup_singleton in Inc.
    iPureIntro. apply Hind.
    - rewrite elem_of_cons in In; destruct In as [->|].
      + simpl. congruence.
      + naive_solver.
    - destruct (S ζ); [ done |].
      destruct Inc as [[] Inc]; inversion Inc.
    - rewrite /L' /res /= elem_of_cons in In. destruct In as [->|In].
      + congruence.
      + apply elem_of_list_fmap_2 in In.
        destruct In as ([] & -> & Eq%Sim). simpl. inversion Eq. congruence. }
  set S' := add_line ξ (aitem vπ) S.
  iAssert (⌜∀ ξ, S ξ ≠ None ↔ S' ξ ≠ None⌝)%I as "%HSNone".
  { iIntros (ξ'). destruct (decide (ξ = ξ')) as [<-|].
    - rewrite /S' /add_line discrete_fun_lookup_insert //. iPureIntro. naive_solver congruence.
    - rewrite /S' /add_line discrete_fun_lookup_insert_ne //. }
  iMod (own_update_2 _ _ _ (● S' ⋅ ◯ line ξ (aitem vπ)) with "●S ξ") as "[●S' #?]".
  { apply auth_update, discrete_fun_singleton_local_update_any. etrans.
    - apply delete_option_local_update, _.
    - apply alloc_option_local_update. done. }
  iModIntro. iSplitL "●S'"; last first.
  { iModIntro. iFrame "ζl". iExists [.{ξ := vπ}]. rewrite big_sepL_singleton.
    iSplitR; [|done]. iPureIntro=> ? Sat. unfold read_proph. rewrite decide_True_pi /=.
    by inversion Sat. }
  iModIntro. iExists S'.
  iFrame "●S'". iPureIntro.
  split;[|split]; last first.
  - setoid_rewrite <- HSNone. apply Hm.
  - setoid_rewrite <- HSNone. apply Hind.
  - exists L'. split.
    { split; [|split; [|done]].
      - intros ζ Hζ. apply Hind; [ naive_solver | congruence |].
        apply elem_of_list_fmap_2 in Hζ.
        destruct Hζ as ([] & -> & Eq%Sim). simpl. inversion Eq. congruence.
      - move => ?? Eqv. apply Dep => ? /Outζl HindL'. apply Eqv. simpl.
        intros ζ Hζ. by apply HindL' in Hζ. }
    have InLNe ζ wπ : .{ζ := wπ} ∈ L → ξ ≠ ζ.
    { move=> /(elem_of_list_fmap_1 pli_pv) ??. by subst. }
    move=> ζ ?. rewrite elem_of_cons. case (decide (ξ = ζ))=> [Eq|Ne].
    { subst ζ. rewrite /S' /add_line discrete_fun_lookup_insert. split.
      - move=> /(inj aitem) ->. by left.
      - move=> [Eq'|/InLNe ?]; [|done]. inversion Eq' as [Eq''].
        assert (Eq''':=eq_sigT_snd Eq''). rewrite ->(proof_irrel _ (eq_refl ξ)) in Eq'''. subst; done. }
    have Eqv : S' ζ = S ζ.
    { rewrite /S' /add_line /discrete_fun_insert. by case (decide (ξ = ζ)). }
    rewrite Eqv Sim. split; [by right|]. case; [|done]=> [=] //.
Qed.

Lemma proph_tok_split E ξ n: ↑prophN ⊆ E →
  proph_ctx -∗ 1:[ξ] ={E}=∗ [∗ nat] i < n, 1:[Proj ξ i].
Proof.
  iIntros (?) "? ξ". destruct (decide (n = 0)) as [->|Hn]; [by auto|].
  iInv prophN as (S) ">((%L & % & %Sim) & %Hind & %Hm & ●S)".

  iDestruct (own_valid with "●S") as %HSv. rewrite auth_auth_valid in HSv.

  iAssert (⌜S ξ = fitem 1⌝)%I as %HSξ.
  { iDestruct (own_valid_2 with "●S ξ") as %[Inc HS]%auth_both_valid_discrete.
    apply (discrete_fun_included_spec_1 _ _ ξ) in Inc.
    rewrite /line in Inc. rewrite discrete_fun_lookup_singleton in Inc.
    specialize (HS ξ). destruct (S ξ); [| destruct Inc as [[] Inc]; by inversion Inc ].
    apply Some_csum_included in Inc.
    destruct Inc as [->|[(?&?&[=<-]&->&Inc)|(?&?&[=]&?)]]=>//.
    apply Some_included_exclusive in Inc; [|apply _|done]. setoid_subst. done. }
  assert (S ξ ≠ None) by by rewrite HSξ.

  assert (forall i, S (Proj ξ i) ≡ ε) as HSProjξ.
  { intros i. destruct (S (Proj ξ i)) eqn:? =>//.
    destruct (proph_var_independent_proj_not ξ (Proj ξ i)); [|by eauto]. apply Hind.
    - apply pv_proj_neq_self.
    - done.
    - congruence. }

  iMod (own_update_2 with "●S ξ") as "[●S _]".
  { apply auth_update, discrete_fun_singleton_local_update_any.
    apply delete_option_local_update, _. }

  rewrite -(big_sepL_big_sepN (vreplicate n ()) (λ k _, 1:[Proj ξ k])%I).

  rewrite -big_opL_own; [|by destruct n]. clear Hn. rewrite -big_opL_auth_frag.

  set (S' := (λ ζ, if decide (ξ = ζ) then ε
                  else match ζ with
                  | Proj ξ' i => if decide (ξ' = ξ) then fitem 1 else S ζ
                  | _ => S ζ
                  end) : proph_smryUR).

  set (R := (λ ζ, match ζ with
                  | Proj ξ' i => if decide (ξ' = ξ ∧ n <= i) then fitem 1 else ε
                  | _ => ε
                  end) : proph_smryUR).

  iMod (own_update _ _ (● S' ⋅ ◯ (_ ⋅ R)) with "●S") as "[$ [$ _]]".
  { apply auth_update_alloc.
    eassert (S' ≡ _ ⋅ _) as HS'op; last first.
    { rewrite HS'op -(right_id _ op (_ ⋅ R)). apply op_local_update_discrete.
      rewrite -HS'op /S'=>_ ζ. destruct decide=>//. destruct ζ; [done|]. by destruct decide. }

    rewrite (_:([^op list] k↦_ ∈ vreplicate n (), line (Proj ξ k) (fitem 1)) ≡
                 λ ζ, match ζ with Proj ξ' i => if decide (ξ' = ξ ∧ i < n) then fitem 1 else ε | _ => ε end); last first.
    { rewrite vec_to_list_replicate. induction n as [|n IH].
      - move=> [|ζ n]//. simpl. destruct decide=>//. intuition lia.
      - replace (Datatypes.S n) with (n+1) by lia. rewrite replicate_add big_opL_app IH /line=>ζ /=.
        rewrite !discrete_fun_lookup_op. destruct ζ as [|ζ n']; [by rewrite discrete_fun_lookup_singleton_ne|].
        rewrite length_replicate !right_id. destruct decide as [[-> ?]|]; [|destruct decide as [[-> ?]|]].
        + rewrite discrete_fun_lookup_singleton_ne ?right_id ?decide_True_pi //. intuition lia. inversion 1; lia.
        + assert (n = n') as -> by intuition lia. by rewrite discrete_fun_lookup_singleton.
        + rewrite discrete_fun_lookup_singleton_ne //. inversion 1. subst. intuition lia. }

    intros ζ; rewrite !discrete_fun_lookup_op /R /S'. destruct (decide (ξ = ζ)) as [<-|];
      [|rewrite discrete_fun_lookup_insert_ne //;
        destruct ζ as [??|ζ i]; [|destruct (decide (ζ = ξ)) as [->|Hξζ]]].
      - rewrite discrete_fun_lookup_insert right_id. destruct ξ; [done|].
        do 2 destruct decide as [[[]%pv_proj_neq_self _]|]; done.
      - by rewrite !left_id.
      - rewrite HSProjξ. do 2 destruct decide as [[]|]=>//; intuition lia.
      - rewrite !decide_False ?left_id //; by intuition. }

  iPureIntro. split; [| done ]. split; [|split].

  - exists L. split; [ done |]. intros ξ' vπ. rewrite -Sim /S'.
    destruct (decide (ξ = ξ')) as [<- |].
    { rewrite HSξ. split; inversion 1 as [?? Eq|]. inversion Eq. }
    destruct ξ'; [done|]. destruct (decide (ξ' = ξ)) as [->|]; [|done].
    rewrite HSProjξ. split; inversion 1 as [?? Eq|]. inversion Eq.

  - intros ξ' ζ'. unfold S'.
    destruct (decide (ξ = ζ')), (decide (ξ = ξ'))=>// ?.
    destruct ξ', ζ'; repeat destruct decide; subst; intros;
      ((by apply Hind) ||
       (by apply proph_var_independent_Proj_l, Hind) ||
       (by apply proph_var_independent_Proj_r, Hind) || idtac).
    apply proph_var_independent_Proj_ne. congruence.

  - destruct Hm as (m & Hm'). exists m. intros ξ'. unfold S'.
    destruct decide; [done|]. destruct ξ'; [by apply Hm'|].
    destruct decide as [->|]; [|by apply Hm']. intros _. simpl. by apply Hm'.
Qed.

(** Manipulating Prophecy Observations *)

Implicit Type φπ ψπ: proph Prop.

Lemma proph_obs_true φπ : (∀π, φπ π) → ⊢ ⟨π, φπ π⟩.
Proof. move=> ?. iExists []. by iSplit. Qed.

Lemma proph_obs_impl φπ ψπ : (∀π, φπ π → ψπ π) → .⟨φπ⟩ ⊢ .⟨ψπ⟩.
Proof. move=> Imp. do 2 f_equiv. move=> ?. by apply Imp. Qed.

Lemma proph_obs_eq φπ ψπ : (∀π, φπ π = ψπ π) → .⟨φπ⟩ ⊢ .⟨ψπ⟩.
Proof. move=> Eq. apply proph_obs_impl=> ?. by rewrite Eq. Qed.

Lemma proph_obs_and φπ ψπ : .⟨φπ⟩ -∗ .⟨ψπ⟩ -∗ ⟨π, φπ π ∧ ψπ π⟩.
Proof.
  iIntros "(%L & %Toφπ & L) (%L' & %Toψπ & L')". iExists (L ++ L'). iFrame "L L'".
  iPureIntro=> ? /Forall_app[??]. split; by [apply Toφπ|apply Toψπ].
Qed.

Global Instance proph_obs_from_sep φπ ψπ : FromSep ⟨π, φπ π ∧ ψπ π⟩ .⟨φπ⟩ .⟨ψπ⟩.
Proof. rewrite /FromSep. iIntros "#[??]". by iApply proph_obs_and. Qed.
Global Instance proph_obs_combine_sep_as φπ ψπ : CombineSepAs .⟨φπ⟩ .⟨ψπ⟩ ⟨π, φπ π ∧ ψπ π⟩.
Proof. rewrite /CombineSepAs. iIntros "#[??]". by iApply proph_obs_and. Qed.

Lemma proph_obs_sat E φπ :
  ↑prophN ⊆ E → proph_ctx -∗ .⟨φπ⟩ ={E}=∗ ⌜∃π₀, φπ π₀⌝.
Proof.
  iIntros "% ? (%L' & %Toφπ & #L')". iInv prophN as (S) ">[(%L & %Ok & %Sim) (%Hind & %Hbound & ●S)]".
  move: (Ok)=> /proph_ok_sat [π /Forall_forall Sat]. iModIntro.
  iAssert ⌜π ◁ L'⌝%I as %?; last first.
  { iSplitL; last first. { iPureIntro. exists π. by apply Toφπ. }
    iModIntro. iExists S. iFrame "% ●S". iPureIntro. by exists L. }
  rewrite /proph_sat Forall_forall. iIntros ([ξ vπ] In)=>/=.
  iAssert (proph_atom .{ξ := vπ}) with "[L']" as "ξvπ".
  { iApply big_sepL_elem_of; by [apply In|]. }
  iDestruct (own_valid_2 with "●S ξvπ") as %ValBoth. iPureIntro.
  move: ValBoth=> /auth_both_valid_discrete [Inc Val]. apply (Sat .{ξ := vπ}), Sim.
  move/(discrete_fun_included_spec_1 _ _ ξ) in Inc.
  rewrite /line in Inc. rewrite discrete_fun_lookup_singleton in Inc.
  specialize (Val ξ).
  destruct (S ξ); [| destruct Inc as [[] Inc]; inversion Inc ].
  apply Some_csum_included in Inc as [->|[(? & ? & [=] & ?)|(? & ? & [= <-] & -> & Hvπ)]] => //.
  rewrite Some_included_total in Hvπ.
  apply (agree_valid_included _ _ Val) in Hvπ.
  by rewrite -Hvπ.
Qed.

Lemma proph_obs_false E φπ :
  ↑prophN ⊆ E → (∀π, ¬ φπ π) → proph_ctx -∗ .⟨φπ⟩ ={E}=∗ False.
Proof.
  iIntros (? Neg) "PROPH Obs".
  iMod (proph_obs_sat with "PROPH Obs") as %[? Ex]; [done|]. by apply Neg in Ex.
Qed.

End proph.

Global Opaque proph_ctx proph_tok proph_obs.

(** * Prophecy Equalizer *)

Definition proph_eqz `{!invGS Σ, !prophG Σ} {A} (uπ vπ: proph A) : iProp Σ :=
  ∀E ξl q, ⌜↑prophN ⊆ E ∧ vπ ./ ξl⌝ -∗ q:+[ξl] ={E}=∗ ⟨π, uπ π = vπ π⟩ ∗ q:+[ξl].
Notation "uπ :== vπ" := (proph_eqz uπ vπ) (at level 70, format "uπ  :==  vπ") : bi_scope.

Section proph_eqz.
Context `{!invGS Σ, !prophG Σ}.

(** ** Constructing Prophecy Equalizers *)

Lemma proph_eqz_token ξ (vπ: proph (pv_ty ξ)) : proph_ctx -∗ 1:[ξ] -∗ read_proph ξ :== vπ.
Proof.
  iIntros "PROPH ξ" (???[??]) "ξl". by iMod (proph_resolve with "PROPH ξ ξl").
Qed.

Lemma proph_eqz_obs {A} (uπ vπ: proph A) : ⟨π, uπ π = vπ π⟩ -∗ uπ :== vπ.
Proof. iIntros "?" (???[??]) "? !>". iFrame. Qed.

Lemma proph_eqz_refl {A} (vπ: proph A) : ⊢ vπ :== vπ.
Proof. iApply proph_eqz_obs. by iApply proph_obs_true. Qed.

Lemma proph_eqz_modify {A} (uπ uπ' vπ: proph A) :
  ⟨π, uπ' π = uπ π⟩ -∗ uπ :== vπ -∗ uπ' :== vπ.
Proof.
  iIntros "Obs Eqz" (???[??]) "ξl". iMod ("Eqz" with "[%//] ξl") as "[Obs' $]".
  iModIntro. iCombine "Obs Obs'" as "?". by iApply proph_obs_impl; [|done]=> ?[->].
Qed.

Lemma proph_eqz_constr {A B} f `{!@Inj A B (=) (=) f} uπ vπ :
  uπ :== vπ -∗ f ∘ uπ :== f ∘ vπ.
Proof.
  iIntros "Eqz" (???[? Dep]) "ξl". move/proph_dep_destr in Dep.
  iMod ("Eqz" with "[%//] ξl") as "[Obs $]". iModIntro.
  iApply proph_obs_impl; [|by iApply "Obs"]=> ??/=. by f_equal.
Qed.

Lemma proph_eqz_constr2 {A B C} f `{!@Inj2 A B C (=) (=) (=) f} uπ uπ' vπ vπ' :
  uπ :== vπ -∗ uπ' :== vπ' -∗ f ∘ uπ ⊛ uπ' :== f ∘ vπ ⊛ vπ'.
Proof.
  iIntros "Eqz Eqz'" (???[? Dep]) "ξl". move: Dep=> /proph_dep_destr2[??].
  iMod ("Eqz" with "[%//] ξl") as "[Obs ξl]".
  iMod ("Eqz'" with "[%//] ξl") as "[Obs' $]". iModIntro.
  iCombine "Obs Obs'" as "?". by iApply proph_obs_impl; [|done]=>/= ?[->->].
Qed.

Lemma proph_eqz_constr3 {A B C D} f `{!@Inj3 A B C D (=) (=) (=) (=) f}
    uπ₀ uπ₁ uπ₂ vπ₀ vπ₁ vπ₂ :
  uπ₀ :== vπ₀ -∗ uπ₁ :== vπ₁ -∗ uπ₂ :== vπ₂ -∗
  f ∘ uπ₀ ⊛ uπ₁ ⊛ uπ₂ :== f ∘ vπ₀ ⊛ vπ₁ ⊛ vπ₂.
Proof.
  iIntros "Eqz₀ Eqz₁ Eqz₂" (???[? Dep]) "ξl". move: Dep=> /proph_dep_destr3[?[??]].
  iMod ("Eqz₀" with "[%//] ξl") as "[Obs ξl]".
  iMod ("Eqz₁" with "[%//] ξl") as "[Obs' ξl]". iCombine "Obs Obs'" as "Obs".
  iMod ("Eqz₂" with "[%//] ξl") as "[Obs' $]". iCombine "Obs Obs'" as "?".
  by iApply proph_obs_impl; [|done]=>/= ?[[->->]->].
Qed.

Lemma proph_eqz_eq {A} (uπ uπ' vπ vπ': proph A) :
  uπ = uπ' → vπ = vπ' → uπ :== vπ -∗ uπ' :== vπ'.
Proof. iIntros (->->) "$". Qed.

Lemma proph_eqz_prod {A B} (uπ vπ: proph (A * B)) :
  fst ∘ uπ :== fst ∘ vπ -∗ snd ∘ uπ :== snd ∘ vπ -∗ uπ :== vπ.
Proof.
  iIntros "Eqz Eqz'". iDestruct (proph_eqz_constr2 with "Eqz Eqz'") as "?".
  by rewrite -!surjective_pairing_fun.
Qed.

Lemma proph_eqz_vinsert {A n} xπ yπ (zπl: vec (proph A) n) i :
  xπ :== yπ -∗ vapply (vinsert i xπ zπl) :== vapply (vinsert i yπ zπl).
Proof.
  iIntros "Eqz". rewrite !vapply_insert_backmid.
  iApply (proph_eqz_constr3 with "[] Eqz []"); iApply proph_eqz_refl.
Qed.

Lemma proph_eqz_vinsert_left {A n} xπ yπ (zπl: vec A n) i :
  xπ :== (const yπ) -∗ (λ π, vinsert i (xπ π) zπl) :== const (vinsert i yπ zπl).
Proof.
  iIntros "Eqz". rewrite vinsert_backmid vinsert_backmid_funext.
  iApply (proph_eqz_constr3 with "[] Eqz []"); iApply proph_eqz_refl.
Qed.

End proph_eqz.
