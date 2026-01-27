From lrust.typing Require Export type.
From lrust.typing Require Import typing.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅: syn_type).

Section maybe_uninit.
  Context `{!typeG Σ}.

  (* Rust's mem::MaybeUninit<T> *)
  Program Definition maybe_uninit {𝔄} (ty: type 𝔄) : type (optionₛ 𝔄) := {|
    ty_size := ty.(ty_size);  ty_lfts := ty.(ty_lfts);  ty_E := ty.(ty_E);
    ty_own v d tid vl :=
      match v return _ with
      | Some v' => ty.(ty_own) v' d tid vl
      | None => ⌜length vl = ty.(ty_size)⌝
      end;
    ty_shr v d κ tid l :=
      match v return _ with
      | Some v' => ty.(ty_shr) v' d κ tid l
      | None => uninit_shr κ l ty.(ty_size) 0
      end;
  |}%I.
  Next Obligation. move=> ?? [] //. apply ty_size_eq. Qed.
  Next Obligation. move=> ???? [] * //. by iApply ty_own_depth_mono. Qed.
  Next Obligation. move=> ???? [] * //. by iApply ty_shr_depth_mono. Qed.
  Next Obligation.
    move=> ???? [] * //; iIntros "#?"; by [iApply ty_shr_lft_mono | iApply uninit_shr_shorten].
  Qed.
  Next Obligation.
    move=> ??? [] *; iIntros "#LFT In Bor κ".
    - by iMod (ty_share with "LFT In Bor κ") as "Upd".
    - iMod (bor_to_uninit_shr with "LFT Bor κ") as "$"; [done|].
      by iApply step_fupdN_full_intro.
  Qed.

  Global Instance maybe_uninit_ne {𝔄} : NonExpansive (@maybe_uninit 𝔄).
  Proof. solve_ne_type. Qed.
End maybe_uninit.

Notation "?" := maybe_uninit : lrust_type_scope.

Section typing.
  Context `{!typeG Σ}.

  Global Instance maybe_uninit_type_ne {𝔄} : TypeNonExpansive (maybe_uninit (𝔄:=𝔄)).
  Proof.
    constructor; [by apply type_lft_morphism_id_like|done| |];
      move=>/= ??? EQsz ???? [] /= *; rewrite ?EQsz //.
  Qed.

  Global Instance maybe_uninit_copy {𝔄} (ty: type 𝔄) : Copy ty → Copy (? ty).
  Proof.
    move=> ?. split; [apply _|]=>- [] * /=; iIntros "LFT ty Na κ".
    - iMod (copy_shr_acc with "LFT ty Na κ") as (??) "($& ↦ &?& Toκ)"=>//. by iFrame.
    - iMod (uninit_shr_acc with "LFT ty κ") as (???) "[↦ Toκ]"; [solve_ndisj|].
      iModIntro. iExists _, _.
      iDestruct (na_own_acc with "Na") as "[$ ToNa]"; [set_solver+|]. iFrame "↦".
      iSplit; [done|]. iIntros "Na". by iDestruct ("ToNa" with "Na") as "$".
  Qed.

  Global Instance maybe_uninit_send {𝔄} (ty: type 𝔄) : Send ty → Send (? ty).
  Proof. move=> ??? [] * //=. Qed.
  Global Instance maybe_uninit_sync {𝔄} (ty: type 𝔄) : Sync ty → Sync (? ty).
  Proof. move=> ??? [] * //=. Qed.

  Lemma maybe_uninit_resolve {𝔄} (ty: type 𝔄) Φ E L :
    resolve E L ty Φ →
    resolve E L (? ty) (λ o π, match o with None => True | Some a => Φ a π end).
  Proof.
    move=> Rslv ?? [] *; iIntros "LFT PROPH E L ty".
    - by iMod (Rslv with "LFT PROPH E L ty").
    - iFrame. iApply step_fupdN_full_intro. by iApply proph_obs_true.
  Qed.

  Lemma maybe_uninit_resolve_just {𝔄} (ty: type 𝔄) E L :
    resolve E L ty (const (const True)) → resolve E L (? ty) (const (const True)).
  Proof. move=> ?. apply resolve_just. Qed.

  Lemma maybe_uninit_subtype {𝔄 𝔅} (f: 𝔄 → 𝔅) ty ty' E L :
    subtype E L ty ty' f → subtype E L (? ty) (? ty') (option_map f).
  Proof.
    move=> Sub ?. iIntros "L". iDestruct (Sub with "L") as "#Sub".
    iIntros "!> E". iDestruct ("Sub" with "E") as "(%EqSz &?& #InOwn & #InShr)".
    do 2 (iSplit; [done|]). iSplit; iModIntro; iIntros ([]) "* //= ?"; by rewrite EqSz.
  Qed.
  Lemma maybe_uninit_eqtype {𝔄 𝔅} (f: 𝔄 → 𝔅) g ty ty' E L :
    eqtype E L ty ty' f g → eqtype E L (? ty) (? ty') (option_map f) (option_map g).
  Proof. move=> [??]. split; by apply maybe_uninit_subtype. Qed.

  Lemma uninit_to_maybe_uninit {𝔄} (ty: type 𝔄) E L :
    subtype E L (↯ ty.(ty_size)) (? ty) (const None).
  Proof.
    iIntros "*_!>_". iSplit; [done|]. iSplit; [by iApply lft_incl_static|].
    iSplit; iIntros "!>** //".
  Qed.

  Definition maybe_uninit_new {𝔄} (ty: type 𝔄): val :=
    fn: [] :=
      let: "r" := new [ #ty.(ty_size)] in
      return: ["r"].

  (* Rust's MaybeUninit::new *)
  Lemma maybe_uninit_new_type {𝔄} (ty: type 𝔄) :
    typed_val (maybe_uninit_new ty) ((fn(∅) → ? ty) (λ _ post '-[], post None)) tt.
  Proof.
    eapply type_fn; [apply _|]=> _ ??[]. simpl_subst. via_tr_impl.
    { iApply type_new; [lia|]. intro_subst. rewrite Nat2Z.id.
      iApply type_jump; [solve_typing| |solve_typing].
      eapply tctx_extract_ctx_elt; [|solve_typing].
      apply tctx_extract_elt_here, own_subtype, uninit_to_maybe_uninit. }
    by move=>/= ??[].
  Qed.

  Lemma into_maybe_uninit {𝔄} (ty: type 𝔄) E L : subtype E L ty (? ty) Some.
  Proof.
    iIntros "*_!>_". iSplit; [done|]. iSplit; [by iApply lft_incl_refl|].
    iSplit; iIntros "!>*?//".
  Qed.

  Definition maybe_uninit_uninit: val := fn: ["x"] := return: ["x"].

  (* Rust's MaybeUninit::uninit *)
  Lemma maybe_uninit_uninit_type {𝔄} (ty: type 𝔄) :
    typed_val maybe_uninit_uninit ((fn(∅; ty) → ? ty) (λ _ post '-[a], post (Some a))) tt.
  Proof.
    eapply type_fn; [apply _|]=> _ ??[?[]]. simpl_subst. via_tr_impl.
    { iApply type_jump; [solve_typing| |solve_typing].
      eapply tctx_extract_ctx_elt; [|solve_typing].
      apply tctx_extract_elt_here, own_subtype, into_maybe_uninit. }
    by move=>/= ??[?[]].
  Qed.

  Lemma maybe_uninit_join {𝔄} (ty: type 𝔄) E L :
    subtype E L (? (? ty)) (? ty) (option_join 𝔄).
  Proof.
    iIntros (?) "_!>_". iSplit; [done|]. iSplit; [by iApply lft_incl_refl|].
    iSplit; iModIntro; iIntros ([]) "* //="; auto.
  Qed.

  Lemma tctx_unwrap_maybe_uninit {𝔄 𝔅l} (ty: type 𝔄) E L (T: tctx 𝔅l) p :
    tctx_incl E L (p ◁ ? ty +:: T) (p ◁ ty +:: T)
      (λ _ post '(o -:: bl), match o with
        Some a => post (a -:: bl) | None => False end).
  Proof.
    split. { by move=> ??????[[?|]?]. }
    iIntros (??[[] ?]?) "_ PROPH _ $ /=[p T] #Obs";
    iMod (proph_obs_sat with "PROPH Obs") as %[??]=>//.
    iDestruct "p" as (???) "?". iModIntro. iExists (_-::_). iFrame. auto.
  Qed.

  Lemma tctx_unwrap_own_maybe_uninit {𝔄 𝔅l} (ty: type 𝔄) n E L (T: tctx 𝔅l) p :
    tctx_incl E L (p ◁ own_ptr n (? ty) +:: T) (p ◁ own_ptr n ty +:: T)
      (λ _ post '(o -:: bl), match o with
        Some a => post (a -:: bl) | None => False end).
  Proof.
    split. { by move=> ??????[[?|]?]. }
    iIntros (??[[] ?]?) "_ PROPH _ $ /=[p T] #Obs";
    iMod (proph_obs_sat with "PROPH Obs") as %[??]=>//.
    iDestruct "p" as ([[]|][|]?) "[⧖ own]"=>//=.
    iDestruct "own" as "[(% & ↦ & ty) †]". iModIntro.
    iExists (_-::_). iFrame "T Obs". iFrame. iExists _. iSplit; [done|]. iFrame.
  Qed.

  Definition maybe_assume_uninit: val := fn: ["x"] := return: ["x"].

  (* Rust's MaybeUninit::assume_uninit *)
  Lemma maybe_assume_uninit_type {𝔄} (ty: type 𝔄) :
    typed_val maybe_assume_uninit ((fn(∅; ? ty) → ty)
      (λ _ post '-[o], match o with Some a => post a | None => False end)) tt.
  Proof.
    eapply type_fn; [apply _|]=> _ ??[?[]]. simpl_subst. via_tr_impl.
    { iApply type_jump; [solve_typing| |solve_typing].
      eapply tctx_extract_ctx_elt; [apply tctx_unwrap_own_maybe_uninit|solve_typing]. }
    by move=>/= ??[?[]].
  Qed.

  Lemma tctx_unwrap_shr_maybe_uninit {𝔄 𝔅l} (ty: type 𝔄) κ E L (T: tctx 𝔅l) p :
    tctx_incl E L (p ◁ &shr{κ} (? ty) +:: T) (p ◁ &shr{κ} ty +:: T)
      (λ _ post '(o -:: bl), match o with
        Some a => post (a -:: bl) | None => False end).
  Proof.
    split. { by move=> ??????[[?|]?]. }
    iIntros (??[[] ?]?) "_ PROPH _ $ /=[p T] #Obs";
    iMod (proph_obs_sat with "PROPH Obs") as %[??]=>//. iModIntro.
    iDestruct "p" as ([[]|][|]?) "[⧖ mty]"=>//. iExists (_-::_). iFrame "Obs". by iFrame.
  Qed.

  Definition maybe_assume_uninit_shr: val := fn: ["x"] := return: ["x"].

  (* Rust's MaybeUninit::assume_uninit_ref *)
  Lemma maybe_assume_uninit_shr_type {𝔄} (ty: type 𝔄) :
    typed_val maybe_assume_uninit_shr ((fn<α>(∅; &shr{α} (? ty)) → &shr{α} ty)
      (λ _ post '-[o], match o with Some a => post a | None => False end)) tt.
  Proof.
    eapply type_fn; [apply _|]=> ???[x[]]. simpl_subst.
    iIntros (?[[][]]?) "LFT #TIME #PROPH E Na L C /=[p _] #Obs";
    iMod (proph_obs_sat with "PROPH Obs") as %[??]=>//.
    rewrite tctx_hasty_val. iDestruct "p" as ([|d]) "[⧖ bmty]"=>//.
    case x as [[|l|]|]=>//=. rewrite split_mt_ptr. iDestruct "bmty" as "[↦mty †]".
    case d as [|]; [by iDestruct "↦mty" as ">[]"|]=>/=. wp_seq.
    iDestruct "↦mty" as (?) "[↦ ?]". wp_seq.
    rewrite cctx_interp_singleton. iApply ("C" $! [# #l] -[_] with "Na L [-] []").
    iSplit; [|done]. rewrite tctx_hasty_val. iExists _. iFrame "⧖ †". iNext.
    rewrite split_mt_ptr. iExists _. iFrame. done.
  Qed.

  Lemma tctx_unwrap_uniq_maybe_uninit {𝔄 𝔅l} (ty: type 𝔄) κ E L (T: tctx 𝔅l) p :
    lctx_lft_alive E L κ →
    tctx_incl E L (p ◁ &uniq{κ} (? ty) +:: T) (p ◁ &uniq{κ} ty +:: T)
      (λ π post '((o, i) -:: bl),
        match o with
        | Some a => ∀i',
           @read_proph i (optionₛ 𝔄) π = Some (read_proph i' π) → post ((a, i') -:: bl)
        | None => False
        end).
  Proof.
    move=> Alv. split.
    { move=> ??????[[[]?]?]; set_solver. }
    iIntros (??[[v ξ]?]?) "LFT #PROPH E L /=[p T] #Obs".
    iDestruct "p" as ([[]|]??) "(_ &#?& uniq)"=>//.
    iDestruct "uniq" as (????) "[Vo Bor]".
    iMod (lctx_lft_alive_tok with "E L") as (?) "(κ & L & ToL)"; [done..|].
    iMod (bor_acc_cons with "LFT Bor κ") as "[big ToBor]"; [done|].
    iMod (bi.later_exist_except_0 with "big") as (o ?) "(>#⧖ & Pc &%& >↦ & ty)".
    iMod (uniq_strip_later with "Vo Pc") as (<-%const_inj <-) "[Vo Pc]". simpl.
    iMod (proph_obs_sat with "PROPH Obs") as %[??]; [done|]. destruct v as [a|]=>//.
    iMod (uniq_intro (const a) with "PROPH") as (ζ γ' ?) "[Vo' Pc']" ; [done|].
    iDestruct (uniq_proph_tok with "Vo' Pc'") as "(Vo' & ζ & Pc')".
    iMod (uniq_preresolve (𝔄:=optionₛ _) γ ξ [ζ] (Some ∘ read_proph ζ) with "PROPH Vo Pc [$ζ //]")
      as "(Obs' & [ζ _] & ToPc)"; [done|done|apply proph_dep_constr, proph_dep_read_proph|].
    iSpecialize ("Pc'" with "ζ"). iCombine "Obs' Obs" as "#?". iClear "Obs".
    iMod ("ToBor" with "[ToPc] [↦ ty Pc']") as "[Bor κ]"; last first.
    - iMod ("ToL" with "κ L") as "$". iModIntro.
      iExists ((a, ζ) -:: _). iFrame "T". iSplit; last first.
      { iApply proph_obs_impl; [|done]=>/= ?[? Imp]. by apply Imp. }
      iExists _, _. iSplit; [done|]. iFrame "⧖". iSplit; [done|]. by iFrame.
    - iNext. iExists _, _. iFrame "⧖ Pc'". iExists _. iFrame.
    - iIntros "!> big !>!>". iDestruct "big" as (??) "(⧖' & Pc' &%& ↦ & ty)".
      iExists (Some v'), _. iFrame "⧖'". iFrame.
      iDestruct (proph_ctrl_eqz with "PROPH Pc'") as "Eqz"; [done|].
      iApply "ToPc". by iApply proph_eqz_constr.
  Qed.

  Definition maybe_assume_uninit_uniq: val := fn: ["x"] := return: ["x"].

  (* Rust's MaybeUninit::assume_uninit_mut *)
  Lemma maybe_assume_uninit_uniq_type {𝔄} (ty: type 𝔄) :
    typed_val maybe_assume_uninit_uniq
      ((fn<α>(∅; &uniq{α} (? ty)) → &uniq{α} ty)
        (λ π post '-[(o, i)],
          match o with
          | Some a => ∀i', @read_proph i (optionₛ 𝔄) π = Some (@read_proph i' 𝔄 π) → post (a, i')
          | None => False
          end)) tt.
  Proof.
    eapply type_fn; [apply _|]=> α ??[x[]]. simpl_subst.
    iIntros (?[[v ξ][]]?) "LFT #TIME #PROPH E Na L C /=[x _] #Obs".
    rewrite tctx_hasty_val. iDestruct "x" as ([|]) "[⧖ box]"=>//.
    case x as [[|x|]|]=>//=. rewrite split_mt_uniq_bor.
    iDestruct "box" as "[[#In ↦uniq] †]". wp_seq.
    iDestruct "↦uniq" as (???) "(↦ & %&%& Vo & Bor)".
    iMod (lctx_lft_alive_tok α with "E L") as (?) "(α & L & ToL)"; [solve_typing..|].
    iMod (bor_acc_cons with "LFT Bor α") as
      "[(%&%& ⧖' & Pc &%& >↦' & ty) ToBor]"; [done|]. wp_seq.
    iDestruct (uniq_agree with "Vo Pc") as %[<-%const_inj <-].
    iMod (proph_obs_sat with "PROPH Obs") as %[? Hv]; [done|]. destruct v as [a|]=>//.
    iMod (uniq_intro (const a) with "PROPH") as (ζ γ' ?) "[Vo' Pc']" ; [done|].
    iDestruct (uniq_proph_tok with "Vo' Pc'") as "(Vo' & ζ & Pc')".
    iMod (uniq_preresolve (𝔄:=optionₛ _) γ ξ [ζ] (Some ∘ read_proph ζ) with "PROPH Vo Pc [$ζ //]")
      as "(Obs' & [ζ _] & ToPc)"; [done|done|apply proph_dep_constr, proph_dep_read_proph|].
    iSpecialize ("Pc'" with "ζ"). iCombine "Obs' Obs" as "#?". iClear "Obs".
    iMod ("ToBor" with "[ToPc] [⧖' ↦' ty Pc']") as "[Bor α]"; last first.
    - iMod ("ToL" with "α L") as "L". rewrite cctx_interp_singleton.
      iApply ("C" $! [# #x] -[(_, ζ)] with "Na L [-] []"); last first.
      { iApply proph_obs_impl; [|done]=>/= ?[? Imp]. by apply Imp. }
      iSplit; [|done]. rewrite tctx_hasty_val. iExists _. iFrame "⧖ †". iNext.
      rewrite split_mt_uniq_bor. iFrame "In". by iFrame.
    - iFrame.
    - iIntros "!> (%v'' & % & ⧖' & Pc' &%& ↦ & ty) !>!>". iExists (Some v''). iFrame.
      iDestruct (proph_ctrl_eqz with "PROPH Pc'") as "Eqz"; [done|].
      iApply "ToPc". by iApply proph_eqz_constr.
  Qed.
End typing.

Global Hint Resolve maybe_uninit_resolve | 5 : lrust_typing.
Global Hint Resolve maybe_uninit_resolve_just maybe_uninit_subtype maybe_uninit_eqtype : lrust_typing.
