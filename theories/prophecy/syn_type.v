From stdpp Require Import countable.
From iris.prelude Require Import prelude.
From lrust.util Require Import basic vector fancy_lists.
Set Default Proof Using "Type".

(** * Syntax for Coq type *)

Inductive syn_type := proph_varₛ | Zₛ | boolₛ | unitₛ | Propₛ
| optionₛ (_: syn_type) | listₛ (_: syn_type) | vecₛ (_: syn_type) (_: nat)
| prodₛ (_ _: syn_type) | sumₛ (_ _: syn_type) | funₛ (_ _: syn_type)
| xprodₛ (_: list syn_type) | xsumₛ (_: syn_type) (_: list syn_type).

Notation syn_typeb := (syn_type * bool)%type.
Notation syn_typel := (list syn_type).
Notation syn_typebl := (list syn_typeb).

Implicit Type (𝔄 𝔅: syn_type).

Declare Scope syn_type_scope.
Bind Scope syn_type_scope with syn_type.
Delimit Scope syn_type_scope with ST.

Notation "()" := unitₛ : syn_type_scope.

Infix "*" := prodₛ : syn_type_scope.
Infix "+" := sumₛ : syn_type_scope.
Infix "→" := funₛ : syn_type_scope.

Notation "Π!" := xprodₛ : syn_type_scope.
Notation "Σ!" := xsumₛ : syn_type_scope.

(** Decidable Equality *)

Fixpoint syn_type_beq 𝔄 𝔅 : bool :=
  match 𝔄, 𝔅 with
  | proph_varₛ, proph_varₛ
  | Zₛ, Zₛ
  | boolₛ, boolₛ
  | (), ()
  | Propₛ, Propₛ => true

  | optionₛ 𝔄₀, optionₛ 𝔅₀| listₛ 𝔄₀, listₛ 𝔅₀ => syn_type_beq 𝔄₀ 𝔅₀

  | vecₛ 𝔄₀ n, vecₛ 𝔅₀ m => syn_type_beq 𝔄₀ 𝔅₀ && bool_decide (n = m)

  | 𝔄₀ * 𝔄₁, 𝔅₀ * 𝔅₁ | 𝔄₀ + 𝔄₁, 𝔅₀ + 𝔅₁ | 𝔄₀ → 𝔄₁, 𝔅₀ → 𝔅₁ =>
      syn_type_beq 𝔄₀ 𝔅₀ && syn_type_beq 𝔄₁ 𝔅₁

  | Π! 𝔄l, Π! 𝔅l => forall2b syn_type_beq 𝔄l 𝔅l
  | Σ! 𝔄 𝔄l, Σ! 𝔅 𝔅l => syn_type_beq 𝔄 𝔅 && forall2b syn_type_beq 𝔄l 𝔅l

  | _, _ => false
  end%ST.

Lemma syn_type_eq_correct 𝔄 𝔅 : syn_type_beq 𝔄 𝔅 ↔ 𝔄 = 𝔅.
Proof.
  move: 𝔄 𝔅. fix FIX 1=> 𝔄 𝔅.
  destruct 𝔄 as [| | | | | | | | | | |𝔄l|𝔄 𝔄l], 𝔅 as [| | | | | | | | | | |𝔅l|𝔅 𝔅l]=>//=;
  try by rewrite ?andb_True !FIX ?bool_decide_spec; intuition congruence.
  - assert (forall2b syn_type_beq 𝔄l 𝔅l ↔ 𝔄l = 𝔅l) as ->.
    { revert 𝔅l; induction 𝔄l as [|𝔄 𝔄l IH]; move=>[|𝔅 𝔅l] //=. rewrite ?andb_True FIX IH. intuition congruence. }
    intuition congruence.
  - rewrite andb_True.
    assert (forall2b syn_type_beq 𝔄l 𝔅l ↔ 𝔄l = 𝔅l) as ->.
    { revert 𝔅l; induction 𝔄l as [|?? IH]; move=>[|??] //=. rewrite ?andb_True FIX IH. intuition congruence. }
    rewrite FIX.
    intuition congruence.
Qed.
Global Instance syn_type_beq_dec: EqDecision syn_type.
Proof.
  refine (λ 𝔄 𝔅, cast_if (decide (syn_type_beq 𝔄 𝔅)));
  by rewrite -syn_type_eq_correct.
Qed.

Global Instance syn_type_countable : Countable syn_type.
Proof.
  set (enc := fix go (𝔄: syn_type) :=
    match 𝔄 with
    | proph_varₛ => GenLeaf (inl 0)
    | Zₛ => GenLeaf (inl 1)
    | boolₛ => GenLeaf (inl 2)
    | unitₛ => GenLeaf (inl 3)
    | Propₛ => GenLeaf (inl 4)
    | optionₛ 𝔄₀ => GenNode 0 [go 𝔄₀]
    | listₛ 𝔄₀ => GenNode 1 [go 𝔄₀]
    | vecₛ 𝔄₀ n => GenNode 2 [GenLeaf (inr n); go 𝔄₀]
    | prodₛ 𝔄₀ 𝔄₁ => GenNode 3 [go 𝔄₀; go 𝔄₁]
    | sumₛ 𝔄₀ 𝔄₁ => GenNode 4 [go 𝔄₀; go 𝔄₁]
    | funₛ 𝔄₀ 𝔄₁ => GenNode 5 [go 𝔄₀; go 𝔄₁]
    | xprodₛ 𝔄l => GenNode 6 (map go 𝔄l)
    | xsumₛ 𝔄 𝔄l => GenNode 7 (go 𝔄 :: map go 𝔄l)
    end
  ).
  set (dec := fix go t :=
    match t with
    | GenLeaf (inl 0) => proph_varₛ
    | GenLeaf (inl 1) => Zₛ
    | GenLeaf (inl 2) => boolₛ
    | GenLeaf (inl 3) => unitₛ
    | GenLeaf (inl 4) => Propₛ
    | GenNode 0 [x] => optionₛ (go x)
    | GenNode 1 [x] => listₛ (go x)
    | GenNode 2 [GenLeaf (inr n); x] => vecₛ (go x) n
    | GenNode 3 [x; y] => prodₛ (go x) (go y)
    | GenNode 4 [x; y] => sumₛ (go x) (go y)
    | GenNode 5 [x; y] => funₛ (go x) (go y)
    | GenNode 6 l => xprodₛ (map go l)
    | GenNode 7 (x :: l) => xsumₛ (go x) (map go l)
    | _ => unitₛ
    end).

  refine (inj_countable' enc dec _).

  fix IH 1; intros l.
  destruct l as [| | | | | | | | | | | l | ? l ]; simpl; f_equal; try done.
  - induction l as [| ?? IHl ]; [ done |].
    simpl; f_equal; [ apply IH | apply IHl ].
  - induction l as [| ?? IHl ]; [ done |].
    simpl; f_equal; [ apply IH | apply IHl ].
Qed.

(** * Prophecy identifier *)
Inductive proph_var :=
  | Ident (syn_ty: syn_type) (id: positive)
  | Proj (ξ: proph_var) (n: nat).

Global Instance proph_var_eq_dec : EqDecision proph_var.
Proof. solve_decision. Qed.

Global Instance proph_var_inhabited : Inhabited proph_var.
Proof. apply populate. refine (Ident _ _). apply boolₛ. apply inhabitant. Qed.


Fixpoint of_syn_type 𝔄 : Type :=
  match 𝔄 with
  | proph_varₛ => proph_var
  | Zₛ => Z
  | boolₛ => bool
  | unitₛ => ()
  | Propₛ => Prop
  | optionₛ 𝔄₀ => option (of_syn_type 𝔄₀)
  | listₛ 𝔄₀ => list (of_syn_type 𝔄₀)
  | vecₛ 𝔄₀ n => vec (of_syn_type 𝔄₀) n
  | prodₛ 𝔄₀ 𝔄₁ => of_syn_type 𝔄₀ * of_syn_type 𝔄₁
  | sumₛ 𝔄₀ 𝔄₁ => of_syn_type 𝔄₀ + of_syn_type 𝔄₁
  | funₛ 𝔄₀ 𝔄₁ => of_syn_type 𝔄₀ → of_syn_type 𝔄₁
  | xprodₛ 𝔄l => plist of_syn_type 𝔄l
  | xsumₛ 𝔄 𝔄l => psum of_syn_type (𝔄 :: 𝔄l)
  end.
Coercion of_syn_type: syn_type >-> Sortclass.

Global Instance of_syn_type_inhabited 𝔄 : Inhabited 𝔄.
Proof.
  generalize dependent 𝔄.
  fix FIX 1; intros 𝔄.
  induction 𝔄 as [| | | | | | | | | | | l |]; simpl.

  all: apply populate; try exact inhabitant.

  induction l as [| ?? IHl ]; [ done |].
  apply cons_pair.
  + exact inhabitant.
  + apply IHl.
Qed.

Global Instance proph_var_countable : Countable proph_var.
Proof.
  set (enc := fix go (ξ: proph_var) :=
    match ξ with
    | Ident syn id => GenNode 0 [GenLeaf (inl syn); GenLeaf (inr id)]
    | Proj id n => GenNode (S n) [go id]
    end
  ).
  set (dec := fix go t :=
    match t with
    | GenNode 0 [GenLeaf (inl syn); GenLeaf (inr id)] => Ident syn id
    | GenNode (S n) [id] => Proj (go id) n
    | _ => Ident unitₛ 1%positive
    end
  ).

  refine (inj_countable' enc dec _).
  intros 𝔄; induction 𝔄; [ done |].
  simpl. by f_equal.
Qed.

Global Instance proph_var_infinite : Infinite proph_var.
Proof.
  apply (@infinite.search_infinite _ (fun n => Ident unitₛ (Pos.of_nat (S n)))).
  2: { apply _. }
  intros ? ? HeqI.
  inversion HeqI as [HeqP].
  apply Nat2Pos.inj in HeqP; [| lia.. ].
  by inversion HeqP.
Qed.
