From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type.
From lrust.typing Require Import type_context lft_contexts product own uniq_bor.
From lrust.typing Require Import shr_bor mod_ty uninit.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅: syn_type) (𝔄l: syn_typel) (𝔄bl 𝔅bl ℭbl: syn_typebl).

Section product_split.
  Context `{!typeG Σ}.

  (** * General Split/Merger for Plain Pointer Types *)

  Fixpoint ptr_offsets {𝔄l} (tyl: typel 𝔄l) (off: nat) : plist (λ _, nat) 𝔄l :=
    match tyl with
    | +[] => -[]
    | ty +:: tyl => off -:: ptr_offsets tyl (off + ty.(ty_size))
    end.

  Lemma ptr_offsets_add {𝔄l} (tyl: typel 𝔄l) (off off': nat) :
    ptr_offsets tyl (off' + off) = (const (plus off')) -<$> (ptr_offsets tyl off).
  Proof. revert off. induction tyl=>//= ?. rewrite -assoc. f_equal. auto. Qed.

  Definition ptr_covariant (ptr: ∀{𝔄}, type 𝔄 → type 𝔄) : Prop :=
    ∀E L 𝔄 𝔅 (ty: type 𝔄) (ty': type 𝔅) f,
      subtype E L ty ty' f → subtype E L (ptr ty) (ptr ty') f.

  Lemma tctx_split_ptr_xprod {𝔄l} (ptr: ∀{𝔄}, type 𝔄 → type 𝔄) (tyl: typel 𝔄l) E L :
    (∀ {𝔄} (ty: type 𝔄), JustLoc (ptr ty)) → ptr_covariant (@ptr) →
    (∀p 𝔄 𝔅 (ty: type 𝔄) (ty': type 𝔅) (off: Z),
        tctx_incl E L +[p +ₗ #off ◁ ptr (ty * ty')]
          +[p +ₗ #off ◁ ptr ty; p +ₗ #(off + ty.(ty_size)) ◁ ptr ty']
          (λ _ post '-[(a, b)], post -[a; b])) →
    ∀p, tctx_incl E L +[p ◁ ptr (Π! tyl)]
            (htrans (hzip_with (λ _ ty (off: nat), p +ₗ #off ◁ ptr ty) tyl (ptr_offsets tyl 0)))
            (λ _ post '-[al], post (ptrans al)).
  Proof.
    move=> JL HSub Split p. eapply (tctx_incl_trans (const id)); [apply (tctx_to_shift_loc_0 _)|].
    change (#0)%E with (#0%nat)%E. generalize 0%nat. induction tyl as [|???? IH]=>/= off.
    { by eapply tctx_incl_ext; [apply tctx_incl_resolve_head|]=>/= ??[[][]]. }
    eapply tctx_incl_ext.
    { eapply tctx_incl_trans; [by eapply subtype_tctx_incl, HSub, mod_ty_out, _|].
      eapply tctx_incl_trans; [by apply Split|]. apply tctx_incl_tail.
      rewrite -Nat2Z.inj_add. by apply IH. }
    by intros ?? [[][]].
  Qed.

  Lemma tctx_merge_ptr_xprod {𝔄l} (ptr: ∀{𝔄}, type 𝔄 → type 𝔄) (tyl: typel 𝔄l) E L :
    ptr_covariant (@ptr) →
    (∀p 𝔄 𝔅 (ty: type 𝔄) (ty': type 𝔅) (off: Z),
        tctx_incl E L +[p +ₗ #off ◁ ptr ty; p +ₗ #(off + ty.(ty_size)) ◁ ptr ty']
          +[p +ₗ #off ◁ ptr (ty * ty')] (λ _ post '-[a; b], post -[(a, b)])) →
    𝔄l ≠ [] →
    ∀p, tctx_incl E L (htrans (hzip_with (λ _ ty (off: nat), p +ₗ #off ◁ ptr ty) tyl (ptr_offsets tyl 0)))
                      +[p ◁ ptr (Π! tyl)]
                      (λ _ post al, post -[ptrans' al]).
  Proof.
    move=> HSub Merge ? p. eapply (tctx_incl_trans _ (const id)); [|apply (tctx_of_shift_loc_0 _)].
    change (#0)%E with (#0%nat)%E. generalize 0%nat. induction tyl as [|???? IH]=>//= off. destruct tyl.
    { eapply tctx_incl_ext.
      { eapply subtype_tctx_incl, HSub, subtype_trans, mod_ty_in.
        eapply subtype_trans; [apply prod_ty_right_id|].
        apply prod_subtype; solve_typing. }
        by move=> ??[?[]]. }
    eapply tctx_incl_ext.
    { eapply tctx_incl_trans; [|by eapply subtype_tctx_incl, HSub, mod_ty_in].
      eapply tctx_incl_trans; [|by apply Merge]. apply tctx_incl_tail.
      rewrite -Nat2Z.inj_add. by apply IH. }
    by move=>/= ??[?[??]].
  Qed.
End product_split.

Global Hint Unfold ptr_covariant : lrust_typing.

Section product_split.
  Context `{!typeG Σ}.

  (** * Owning Pointers *)

  Lemma tctx_split_own_prod {𝔄 𝔅} n (ty: type 𝔄) (ty': type 𝔅) p E L :
    tctx_incl E L +[p ◁ own_ptr n (ty * ty')]
      +[p +ₗ #0 ◁ own_ptr n ty; p +ₗ #ty.(ty_size) ◁ own_ptr n ty']
      (λ _ post '-[(a, b)], post -[a; b]).
  Proof.
    split; [by intros ?????? [[??][]]|].
    iIntros (??[ab[]]?) "_ _ _ $ [p _] Obs".
    iDestruct "p" as ([[]|][|]Ev) "[#? own]"=>//.
    iDestruct "own" as "[(% & >↦ & (%&%&>->& ty & ty')) †]".
    rewrite heap_mapsto_vec_app -freeable_sz_split.
    iDestruct (ty_size_eq with "ty") as "#>->".
    iDestruct "↦" as "[↦ ↦']". iDestruct "†" as "[† †']". iModIntro.
    iExists -[fst ab; snd ab]. iSplitR "Obs"; last first.
    { iApply proph_obs_eq; [|done]=>/= ?. by case ab. }
    iSplitL "ty ↦ †"; [|iSplitL; [|done]]; iExists _, _;
    (iSplit; [by rewrite/= Ev|]; iSplit; [done|]); [rewrite shift_loc_0|];
    [iFrame "†"|iFrame "†'"]; iNext; iExists _; iFrame.
  Qed.

  Lemma tctx_merge_own_prod {𝔄 𝔅} n (ty: type 𝔄) (ty': type 𝔅) p E L :
    tctx_incl E L +[p +ₗ #0 ◁ own_ptr n ty; p +ₗ #ty.(ty_size) ◁ own_ptr n ty']
      +[p ◁ own_ptr n (ty * ty')] (λ _ post '-[a; b], post -[(a, b)]).
  Proof.
    eapply tctx_incl_ext;
      [eapply tctx_incl_trans; [apply tctx_of_shift_loc_0|]
      |by intros; apply (iff_refl _)].
    split; [by intros ?????? [?[?[]]]|].
    iIntros (??(?&?&[])?) "_ _ _ $ (p & p' &_) Obs".
    iDestruct "p" as ([[]|][|]Ev) "[⧖ own]"=>//.
    iDestruct "p'" as ([[]|][|]Ev') "[⧖' own']"=>//.
    move: Ev'. rewrite/= Ev. move=> [=<-]. iCombine "⧖ ⧖'" as "?".
    iDestruct "own" as "[(% & >↦ & ty) †]".
    iDestruct "own'" as "[(% & >↦' & ty') †']". iModIntro.
    iExists -[_]. iFrame "Obs". iSplitL; [|done]. iExists _, _.
    do 2 (iSplit; [done|]). rewrite/= -freeable_sz_split. iFrame "† †'".
    iNext. iExists (_ ++ _). rewrite heap_mapsto_vec_app.
    iDestruct (ty_size_eq with "ty") as %->. iFrame "↦ ↦'". iExists _, _.
    iSplit; [done|]. iSplitL "ty"; (iApply ty_own_depth_mono; [|done]); lia.
  Qed.

  Definition own_split_xprod_tctx {𝔄l} p n (tyl: typel 𝔄l) :=
    htrans (hzip_with (λ _ ty (off: nat), p +ₗ #off ◁ own_ptr n ty) tyl (ptr_offsets tyl 0)).

  Lemma tctx_split_own_xprod {𝔄l} n (tyl: typel 𝔄l) p E L :
    tctx_incl E L +[p ◁ own_ptr n (Π! tyl)] (own_split_xprod_tctx p n tyl)
      (λ _ post '-[al], post (ptrans al)).
  Proof.
    apply (tctx_split_ptr_xprod (λ _, _)); [apply _|solve_typing|].
    intros. eapply tctx_incl_ext.
    { eapply tctx_incl_trans; [apply tctx_split_own_prod|].
      eapply tctx_incl_trans; [eapply proj1, tctx_shift_loc_assoc|].
      rewrite right_id. eapply tctx_incl_tail.
      eapply tctx_incl_trans; [eapply proj1, tctx_shift_loc_assoc|].
      eapply tctx_incl_refl. }
    done.
  Qed.

  Lemma tctx_merge_own_xprod {𝔄 𝔄l} n (tyl: typel (𝔄 :: 𝔄l)) p E L :
    tctx_incl E L (own_split_xprod_tctx p n tyl) +[p ◁ own_ptr n (Π! tyl)]
      (λ _ post al, post -[ptrans' al]).
  Proof.
    apply (tctx_merge_ptr_xprod (λ _, _)); [solve_typing| |done].
    intros. eapply tctx_incl_ext.
    { eapply tctx_incl_trans; [|apply tctx_merge_own_prod].
      eapply tctx_incl_trans; [|eapply proj2, tctx_shift_loc_assoc].
      rewrite right_id. eapply tctx_incl_tail.
      eapply tctx_incl_trans; [|eapply proj2, tctx_shift_loc_assoc].
      eapply tctx_incl_refl. }
    done.
  Qed.

  (** * Shared References *)

  Lemma tctx_split_shr_prod {𝔄 𝔅} κ (ty: type 𝔄) (ty': type 𝔅) p E L :
    tctx_incl E L +[p ◁ &shr{κ} (ty * ty')]
      +[p +ₗ #0 ◁ &shr{κ} ty; p +ₗ #ty.(ty_size) ◁ &shr{κ} ty']
      (λ _ post '-[(a, b)], post -[a; b]).
  Proof.
    split; [by intros ?????? [[??][]]|].
    iIntros (??[ab[]]?) "_ _ _ $ [p _] Obs !>".
    iDestruct "p" as ([[]|][|]Ev) "[#? own]"=>//. iDestruct "own" as "[ty ty']".
    iExists -[fst ab; snd ab]. iSplitR "Obs"; last first.
    { iApply proph_obs_eq; [|done]=>/= ?. by case ab. }
    iSplitL "ty"; [|iSplitL; [|done]]; iExists _, _;
    (iSplit; [by rewrite/= Ev|]); [rewrite shift_loc_0|]; by iSplit.
  Qed.

  Definition shr_split_xprod_tctx {𝔄l} p κ (tyl: typel 𝔄l) :=
    htrans (hzip_with (λ _ ty (off: nat), p +ₗ #off ◁  &shr{κ} ty) tyl (ptr_offsets tyl 0)).

  Lemma tctx_split_shr_xprod {𝔄l} κ (tyl: typel 𝔄l) p E L :
    tctx_incl E L +[p ◁ &shr{κ} (Π! tyl)] (shr_split_xprod_tctx p κ tyl)
      (λ _ post '-[al], post (ptrans al)).
  Proof.
    apply (tctx_split_ptr_xprod (λ _, _)); [apply _|solve_typing|].
    intros. eapply tctx_incl_ext.
    { eapply tctx_incl_trans; [apply tctx_split_shr_prod|].
      eapply tctx_incl_trans; [eapply proj1, tctx_shift_loc_assoc|].
      rewrite right_id. eapply tctx_incl_tail.
      eapply tctx_incl_trans; [eapply proj1, tctx_shift_loc_assoc|].
      eapply tctx_incl_refl. }
    done.
  Qed.

  (** * Unique References *)

  Lemma tctx_split_uniq_prod {𝔄 𝔅} κ (ty: type 𝔄) (ty': type 𝔅) E L p :
    lctx_lft_alive E L κ →
    tctx_incl E L +[p ◁ &uniq{κ} (ty * ty')]
      +[p +ₗ #0 ◁ &uniq{κ} ty; p +ₗ #ty.(ty_size) ◁ &uniq{κ} ty']
      (λ π post '-[((a, b), ξ)],
          (read_proph (Proj ξ 0) π, read_proph (Proj ξ 1) π) = @read_proph ξ (𝔄 * 𝔅) π →
          post -[(a, Proj ξ 0); (b, Proj ξ 1)]).
  Proof.
    intros Alv. split.
    { intros ?????? [[[??]][]]. set_solver. }
    iIntros (??[[[a b] ξ][]]?) "#LFT #PROPH E L [p _] #Obs".
    iMod (Alv with "E L") as (?) "[κ ToL]"; [done|].
    iDestruct "p" as ([[]|]? Ev) "[_ [#In uniq]]"=>//.
    iDestruct "uniq" as (??? Htyξ) "[ξVo ξBor]". simpl in Htyξ.
    iMod (bor_acc_cons with "LFT ξBor κ") as "[(%&% & >#⧖ & ξPc & ↦ty) ToBor]"; [done|].
    iMod (uniq_strip_later with "ξVo ξPc") as (<-%const_inj <-) "[ξVo ξPc]".
    iMod (uniq_split 2 with "PROPH ξVo ξPc") as "[((%γ1 & Vo1 & Pc1) & (%γ2 & Vo2 & Pc2) & _) ToξPc]"; [done|].
    iMod ("ToBor" with "[ToξPc] [↦ty Pc1 Pc2]") as "[Bor κ]"; last first.
    - iMod ("ToL" with "κ") as "$".
      iMod (bor_sep with "LFT Bor") as "[Bor1 Bor2]"; [done|]. iModIntro.
      iExists -[(a, Proj ξ 0); (b, Proj ξ 1)]. iSplitL; last first.
      { iApply proph_obs_impl; [|done]=>/= ? Imp. apply Imp.
        rewrite !(read_proph_get_proj (𝔄 * 𝔅)) // /compose. by destruct read_proph. }
      rewrite lft_intersect_list_app.
      iSplitL "Vo1 Bor1"; [|iSplit; [|done]]; iExists _, _; iFrame "⧖";
      (iSplit; [by rewrite/= Ev|]); [rewrite shift_loc_0|];
      (iSplit; [|iFrame; by rewrite /= -Htyξ]); iApply lft_incl_trans;
      [|iApply lft_intersect_incl_l| |iApply lft_intersect_incl_r]; done.
    - iNext. iDestruct "↦ty" as (?) "(↦ &%&%&->& ty & ty')".
      rewrite heap_mapsto_vec_app. iDestruct "↦" as "[↦ ↦']".
      iDestruct (ty_size_eq with "ty") as %->. auto with iFrame.
    - iClear "⧖". iIntros "!> [(%&% & ⧖ & Pc1 & ↦ty) (%&% & ⧖' & Pc2 & ↦ty')] !>!>".
      iCombine "⧖ ⧖'" as "⧖"=>/=. iFrame. iExists (_, _). iSplitR "↦ty ↦ty'".
      { iApply "ToξPc". iApply (proph_eqz_prod with "[Pc1] [Pc2]").
        - iDestruct (proph_ctrl_eqz with "PROPH Pc1") as "?". by rewrite /= -Htyξ.
          by rewrite (read_proph_get_proj (𝔄 * 𝔅)).
        - iDestruct (proph_ctrl_eqz with "PROPH Pc2") as "?". by rewrite /= -Htyξ.
          by rewrite (read_proph_get_proj (𝔄 * 𝔅) _ 1). }
      iDestruct "↦ty" as (?) "[↦ ty]". iDestruct "↦ty'" as (?) "[↦' ty']".
      iExists (_ ++ _). rewrite heap_mapsto_vec_app.
      iDestruct (ty_size_eq with "ty") as %->. iFrame "↦ ↦'". iExists _, _.
      iSplit; [done|]. iSplitL "ty"; (iApply ty_own_depth_mono; [|done]); lia.
  Qed.

  Definition uniq_split_xprod_tctx {𝔄l} p κ (tyl: typel 𝔄l) :=
    htrans (hzip_with (λ _ ty (off: nat), p +ₗ #off ◁  &uniq{κ} ty) tyl (ptr_offsets tyl 0)).

  Lemma tctx_split_uniq_xprod {𝔄l} κ (tyl: typel 𝔄l) E L p :
    lctx_lft_alive E L κ →
    tctx_incl E L +[p ◁ &uniq{κ} (Π! tyl)] (uniq_split_xprod_tctx p κ tyl)
      (λ π post '-[(al, ξ)],
        (∀ i: fin _, read_proph (Proj ξ i) π = @read_proph ξ (Π! 𝔄l) π -!! i) →
        post (ptrans (pzip al (pbyidx (λ i, Proj ξ i))))).
  Proof.
    intros Alv. unfold uniq_split_xprod_tctx. split.
    { intros ?? Eq1 ?? Eq2 [[??][]]. apply Morphisms_Prop.iff_iff_iff_impl_morphism; [|apply Eq2].
      apply forall_proper=>i. rewrite !(read_proph_proper _ _ _ Eq1). done. }
    iIntros (??[[xl ξ][]]?) "#LFT #PROPH E L [p _] Obs".
    iMod (Alv with "E L") as (?) "[κ ToL]"; [done|].
    iDestruct "p" as ([[]|]? Ev) "[_ [#In uniq]]"=>//.
    iDestruct "uniq" as (??? Htyξ) "[ξVo ξBor]". simpl in Htyξ.
    iMod (bor_acc_cons with "LFT ξBor κ") as "[(%&% & >#⧖ & ξPc & ↦ty) ToBor]"; [done|].
    iMod (uniq_strip_later with "ξVo ξPc") as (<-%const_inj <-) "[ξVo ξPc]".
    iMod (uniq_split (length 𝔄l) with "PROPH ξVo ξPc") as "[VoPc ToξPc]"; [done|].
    set off0 := 0. set i0 := 0.
    assert (Htyξi: forall i: fin _, pv_ty (Proj ξ (Nat.tail_add i0 i)) = 𝔄l !!ₗ i).
    { intros i. rewrite /= -Htyξ /= decide_True_pi; [apply fin_to_nat_lt|].
      intros ?. by rewrite nat_to_fin_to_nat. }
    iAssert (∃ γl, [∗ nat] i < length 𝔄l,
         .VO[γl !!! i] (const (xl -!! i)) d' ∗ .PC[γl !!! i] (Proj ξ (Nat.tail_add i0 i)) (const (xl -!! i)) d')%I
      with "[VoPc]" as (γl) "VoPc".
    { rewrite -(vec_to_list_to_vec (replicate _ ())) exists_big_sepL.
      iDestruct "VoPc" as (γl) "VoPc". rewrite big_sepL_big_sepN.
      setoid_rewrite vlookup_zip_with. simpl fst. revert γl. rewrite length_replicate=>γl.
      iExists γl. iApply (big_sepN_impl with "VoPc"). iIntros "!> %i /=".
      rewrite decide_True_pi; [apply fin_to_nat_lt|]=>?. rewrite nat_to_fin_to_nat. auto. }
    rewrite big_sepN_sep. iDestruct "VoPc" as "[Vo Pc]".
    change (ptr_offsets tyl 0) with (ptr_offsets tyl off0).
    set InBor :=  ([∗ nat] i < length 𝔄l, ∃ v d, ⧖(S d) ∗ .PC[γl !!! i] (Proj ξ (Nat.tail_add i0 i)) (const v) d ∗
                      (l +ₗ (ptr_offsets tyl off0) -!! i) ↦∗: ty_own (tyl +!! i) v d tid)%I.
    iMod ("ToBor" $! InBor with "[ToξPc] [↦ty Pc]") as "[Bor κ]"; last first.
    - iMod ("ToL" with "κ") as "$".
      change (λ i: fin (length 𝔄l), Proj ξ i) with (λ i: fin (length 𝔄l), Proj ξ (Nat.tail_add i0 i)).
      iDestruct (proph_obs_impl with "Obs") as "$".
      { intros π Hπ. apply Hπ. intros i.
        assert(HProj:=read_proph_get_proj (Π!𝔄l) ξ i).
        rewrite /compose /= (decide_True_pi (fin_to_nat_lt _)) nat_to_fin_to_nat in HProj.
        by rewrite HProj. }
      clear γ post Htyξ. clearbody i0 off0. subst InBor.
      iInduction 𝔄l as [|𝔄 𝔄l] "IH" forall (i0 off0 Htyξi);
        inv_hlist tyl; [done|]; intros ty tyl. destruct xl as [x xl]. simpl in γl. inv_vec γl=>γ γl.
      rewrite /= lft_intersect_list_app. iDestruct "Vo" as "[Vo Vos]".
      iMod (bor_sep with "LFT Bor") as "[Bor Bors]"; [done|].
      iMod ("IH" $! tyl xl γl (S i0) (off0 + ty.(ty_size)) with "[%] [] Vos Bors") as "A".
      { intros i. apply (Htyξi (FS i)). }
      { iModIntro. iApply (lft_incl_trans with "In"). iApply lft_intersect_incl_r. }
      rewrite tctx_hasty_val'; [|by rewrite /= Ev]. iFrame "⧖ ∗". rewrite (Htyξi Fin.F1).
      iSplitL; [|auto]. iApply lft_incl_trans; [done|iApply lft_intersect_incl_l].
    - iNext. iClear (γ Htyξ Htyξi post) "In". rewrite -(shift_loc_0_nat l). fold off0. clearbody i0 off0. subst InBor.
      iInduction 𝔄l as [|𝔄 𝔄l] "IH" forall (i0 off0)=>//. destruct xl as [x xl].
      inv_hlist tyl=>ty tyl /=. simpl in γl. inv_vec γl=>γ γl.
      iDestruct "↦ty" as (vl) "(↦ & %v' & %Hv' & % & % & -> & ty & tyl)".
      iDestruct (ty_size_eq with "ty") as %<-. iFrame "ty".
      rewrite heap_mapsto_vec_app. iDestruct "↦" as "[$ ↦]".
      destruct v' as [v1 v2]; inversion_clear Hv'; subst. simpl.
      iFrame "⧖". iDestruct "Pc" as "[$ Pc]". rewrite shift_loc_assoc_nat.
      iApply ("IH" $! _ _ _ (S _) with "[$↦ $tyl] Pc").
    - iIntros "!> Bor !>!>".
      iAssert (∃ (yl:  Π!%ST 𝔄l) (d: nat),
                  ⧖(S d) ∗ (l +ₗ off0) ↦∗: ty_own (Π! tyl) yl d tid ∗
                  ([∗ nat] i < length 𝔄l, read_proph (Proj ξ (Nat.tail_add i0 i)) :== const (yl -!! i)))%I
          with "[Bor]" as (yl d'') "($ & tyl & Eqz)".
      { iClear (γ post Htyξ) "In". clearbody i0 off0. subst InBor. clear xl.
        iInduction 𝔄l as [|𝔄 𝔄l] "IH" forall (i0 off0 Htyξi); inv_hlist tyl; [|intros ty tyl].
        { iFrame "⧖". iExists -[]. iSplitL; [iExists []; rewrite heap_mapsto_vec_nil=>//|done]. }
        simpl in γl. inv_vec γl=>γ γl.
        iDestruct "Bor" as "[(%y & %d1 & ⧖1 & Pc & %wl1 & ↦1 & ty) Bors]".
        iDestruct ("IH" $! tyl γl (S i0) _ with "[%] Bors") as (yl d2) "(⧖2 & (%wl2 & ↦2 & tyl) & Eqz)".
        { intros i. apply (Htyξi (FS i)). }
        iClear "IH". iCombine "↦1 ↦2" as "↦". iDestruct (ty_size_eq with "ty") as %EQw1.
        rewrite -EQw1 -shift_loc_assoc_nat -heap_mapsto_vec_app. iFrame "↦".
        iExists (_ -:: _), (d1 `max` d2). iCombine "⧖1 ⧖2" as "$". iSplitL "ty tyl".
        - simpl. iExists ((_, _)).
          iDestruct (ty_own_depth_mono with "ty") as "$"; [lia|].
          iDestruct (ty_own_depth_mono with "tyl") as "$"; [lia|].
          by eauto.
        - iFrame. iApply (proph_ctrl_eqz with "PROPH Pc"). apply (Htyξi Fin.F1). }
      rewrite shift_loc_0 /=. iFrame "tyl". iApply "ToξPc". subst i0 off0.
      rewrite /read_proph /=. generalize (get ξ). rewrite -Htyξ /proj_syn_type=>read.
      rewrite decide_True_pi. simpl eq_rect. iClear "In ⧖". clear. iInduction 𝔄l as [|𝔄 𝔄l] "IH".
      { destruct yl. iApply proph_eqz_eq; [done| |iApply proph_eqz_refl]. fun_ext=>?. by destruct read. }
      destruct yl as [y yl]. iDestruct "Eqz" as "[Eqz1 Eqz2]".
      assert (∀ A B, @Inj2 A B _ eq eq eq cons_pair).
      { intros ?????? [= -> ->]. auto. }
      iApply proph_eqz_eq; [|done|iApply (proph_eqz_constr2 cons_pair (phd ∘ read) (ptl ∘ read) with "[Eqz1] [Eqz2]")].
      { fun_ext=>?. unfold compose, s_comb. by destruct read. }
      + rewrite /= decide_True_pi /=. iApply proph_eqz_eq; [|done|iFrame].
        fun_ext=>π. unfold compose. by destruct (read π).
      + iApply "IH". iClear "IH". iApply (big_sepN_impl with "Eqz2"). fold (length 𝔄l). iIntros (i) "!> H".
        iApply proph_eqz_eq; [|done..]. fun_ext=>π.
        pose proof (fin_to_nat_lt i).
        rewrite (decide_True_pi (P:=FS i < length (𝔄 :: 𝔄l))); [simpl; lia|]. intros ?.
        rewrite (decide_True_pi (P:=i < length 𝔄l)) nat_to_fin_to_nat (decide_True_pi eq_refl) /=
          nat_to_fin_to_nat (decide_True_pi eq_refl) /=.
        by destruct (read π).
  Qed.

  (** * Splitting with [tctx_extract_elt]. *)

  (* We do not state the extraction lemmas directly, because we want the
     automation system to be able to perform e.g., borrowing or splitting after
     splitting. *)

  Lemma tctx_extract_split_own_prod {𝔄b 𝔅 ℭ 𝔇l 𝔈l} (t: tctx_elt 𝔄b) n
      (ty: type 𝔅) (ty': type ℭ) (T: tctx 𝔇l) (T': tctx 𝔈l) tr p E L :
    tctx_extract_elt E L t
      +[p +ₗ #0 ◁ own_ptr n ty; p +ₗ #ty.(ty_size) ◁ own_ptr n ty'] T' tr →
    tctx_extract_elt E L t (p ◁ own_ptr n (ty * ty') +:: T) (T' h++ T)
      (λ π post '((b, c) -:: dl), tr π (λ '(a -:: el), post (a -:: el -++ dl)) -[b; c]).
  Proof.
    move=> Extr. eapply tctx_incl_ext.
    { eapply (tctx_incl_frame_r +[_] (_ +:: _)).
      eapply tctx_incl_trans; [apply tctx_split_own_prod|done]. }
    destruct Extr as [Htr _]=>/= ??[[??]?]. apply Htr=>// - [??] //.
  Qed.

  Lemma tctx_extract_split_own_xprod {𝔄b 𝔄l 𝔅l ℭl} (t: tctx_elt 𝔄b) n
      (tyl: typel 𝔄l) (T: tctx 𝔅l) (T': tctx ℭl) tr p E L :
    tctx_extract_elt E L t (own_split_xprod_tctx p n tyl) T' tr →
    tctx_extract_elt E L t (p ◁ own_ptr n (Π! tyl) +:: T) (T' h++ T)
      (λ π post '(al -:: bl), tr π (λ '(a -:: cl), post (a -:: cl -++ bl)) (ptrans al)).
  Proof.
    move=> Extr. eapply tctx_incl_ext.
    { eapply (tctx_incl_frame_r +[_] (_ +:: _)).
      eapply tctx_incl_trans; by [apply tctx_split_own_xprod|]. }
    destruct Extr as [Htr _]=>/= ??[??]. by apply Htr=>// - [??].
  Qed.

  Lemma tctx_extract_split_shr_prod {𝔄b 𝔅 ℭ 𝔇l 𝔈l} (t: tctx_elt 𝔄b) κ
      (ty: type 𝔅) (ty': type ℭ) (T: tctx 𝔇l) (T': tctx 𝔈l) tr p E L :
    tctx_extract_elt E L t +[p +ₗ #0 ◁ &shr{κ} ty; p +ₗ #ty.(ty_size) ◁ &shr{κ} ty'] T' tr →
    tctx_extract_elt E L t (p ◁ &shr{κ} (ty * ty') +:: T)
      (p ◁ &shr{κ} (ty * ty') +:: T' h++ T) (λ π post '((b, c) -:: dl),
        tr π (λ '(a -:: el), post (a -:: (b, c) -:: el -++ dl)) -[b; c]).
  Proof.
    move=> ?. eapply tctx_incl_ext.
    { eapply (tctx_incl_frame_r +[_] (_+::_+::_)).
      eapply tctx_incl_trans; [apply copy_tctx_incl, _|].
      eapply tctx_incl_trans; [|apply tctx_incl_swap].
      apply (tctx_incl_frame_l _ _ +[_]).
      eapply tctx_incl_trans; [apply tctx_split_shr_prod|done]. }
    by move=>/= ??[[??]?].
  Qed.

  Lemma tctx_extract_split_shr_xprod {𝔄b 𝔄l 𝔅l ℭl} (t: tctx_elt 𝔄b) κ
      (tyl: typel 𝔄l) (T: tctx 𝔅l) (T': tctx ℭl) tr p E L :
    tctx_extract_elt E L t (shr_split_xprod_tctx p κ tyl) T' tr →
    tctx_extract_elt E L t (p ◁ &shr{κ} (Π! tyl) +:: T) (p ◁ &shr{κ} (Π! tyl) +:: T' h++ T)
      (λ π post '(al -:: bl), tr π (λ '(a -:: cl), post (a -:: al -:: cl -++ bl)) (ptrans al)).
  Proof.
    move=> ?. eapply tctx_incl_ext.
    { eapply (tctx_incl_frame_r +[_] (_+::_+::_)).
      eapply tctx_incl_trans; [apply copy_tctx_incl, _|].
      eapply tctx_incl_trans; [|apply tctx_incl_swap].
      apply (tctx_incl_frame_l _ _ +[_]).
      eapply tctx_incl_trans; by [apply tctx_split_shr_xprod|]. }
    by move=>/= ??[??].
  Qed.

  Lemma tctx_extract_split_uniq_prod {𝔄b 𝔅 ℭ 𝔇l 𝔈l} (t: tctx_elt 𝔄b) κ
      (ty: type 𝔅) (ty': type ℭ) (T: tctx 𝔇l) (T': tctx 𝔈l) tr p E L :
    lctx_lft_alive E L κ →
    tctx_extract_elt E L t +[p +ₗ #0 ◁ &uniq{κ} ty; p +ₗ #ty.(ty_size) ◁ &uniq{κ} ty'] T' tr →
    tctx_extract_elt E L t (p ◁ &uniq{κ} (ty * ty') +:: T) (T' h++ T)
      (λ π post '(((b, c), ξ) -:: dl),
          (read_proph (Proj ξ 0) π, read_proph (Proj ξ 1) π) = @read_proph ξ (𝔅 * ℭ) π →
          tr π (λ '(a -:: el), post (a -:: el -++ dl)) -[(b, Proj ξ 0); (c, Proj ξ 1)]).
  Proof.
    move=> ? Extr. eapply tctx_incl_ext.
    - eapply (tctx_incl_frame_r +[_] (_ +:: _)).
      eapply tctx_incl_trans; [by apply tctx_split_uniq_prod|done].
    - intros ??[[[]?]?]. destruct Extr as [Htr _].
      apply Morphisms_Prop.iff_iff_iff_impl_morphism; [done|]. apply Htr; [done|]. by intros [??].
  Qed.

  Lemma tctx_extract_split_uniq_xprod {𝔄 𝔄l 𝔅l ℭl} (t: tctx_elt (𝔄, false)) κ
      (tyl: typel 𝔄l) (T: tctx 𝔅l) (T': tctx ℭl) tr p E L :
    lctx_lft_alive E L κ →
    tctx_extract_elt E L t (uniq_split_xprod_tctx p κ tyl) T' tr →
    tctx_extract_elt E L t (p ◁ &uniq{κ} (Π! tyl) +:: T) (T' h++ T)
      (λ π post '((al, ξ) -:: bl),
          (∀ i: fin _, read_proph (Proj ξ i) π = @read_proph ξ (Π! 𝔄l) π -!! i) →
          tr π (λ al, post (al -++ bl)) (ptrans (pzip al (pbyidx (λ i, Proj ξ i))))).
  Proof.
    move=> ??. eapply tctx_incl_ext.
    { eapply (tctx_incl_frame_r +[_] (_ +:: _)).
      eapply tctx_incl_trans; by [apply tctx_split_uniq_xprod|]. }
    move => /= ? post [[??] l] //.
  Qed.

  (** * Merging with [tctx_extract_elt]. *)

  Lemma tctx_extract_merge_own_prod {𝔄 𝔅 ℭl 𝔇l} n (ty: type 𝔄) (ty': type 𝔅)
      (T: tctx ℭl) (T': tctx 𝔇l) tr p E L :
    tctx_extract_ctx E L
      +[p +ₗ #0 ◁ own_ptr n ty; p +ₗ #ty.(ty_size) ◁ own_ptr n ty'] T T' tr →
    tctx_extract_elt E L (p ◁ own_ptr n (ty * ty')) T T'
      (λ π post, tr π (λ '(a -:: b -:: dl), post ((a, b) -:: dl))).
  Proof.
    move=> Extr. eapply tctx_incl_ext.
    { eapply tctx_incl_trans; [done|]=>/=.
      apply (tctx_incl_frame_r +[_; _] +[_]), tctx_merge_own_prod. }
    destruct Extr as [Htr _]=>/= ??. apply Htr; [ done |]. by case=> [?[??]].
  Qed.

  Lemma tctx_extract_merge_own_xprod {𝔄 𝔄l 𝔅l ℭl} n (tyl: typel (𝔄 :: 𝔄l))
      (T: tctx 𝔅l) (T': tctx ℭl) tr p E L :
    tctx_extract_ctx E L (own_split_xprod_tctx p n tyl) T T' tr →
    tctx_extract_elt E L (p ◁ own_ptr n (Π! tyl)) T T'
      (λ π post, tr π (λ acl, let '(al, cl) := psep acl in post (ptrans' al -:: cl))).
  Proof.
    move=> ?. eapply tctx_incl_ext.
    { eapply tctx_incl_trans; [done|].
      apply (tctx_incl_frame_r _ +[_]), tctx_merge_own_xprod. }
    done.
  Qed.
End product_split.

(* We do not want unification to try to unify the definition of these
   types with anything in order to try splitting or merging. *)
Global Hint Opaque tctx_extract_elt : lrust_typing_merge.

(* We make sure that splitting is tried before borrowing, so that not
   the entire product is borrowed when only a part is needed. *)
Global Hint Resolve tctx_extract_split_own_prod tctx_extract_split_own_xprod
  tctx_extract_split_uniq_prod tctx_extract_split_uniq_xprod | 5 : lrust_typing.
(* For shared references we set the cost high,
   because a shared reference to a whole product remains after split. *)
Global Hint Resolve tctx_extract_split_shr_prod tctx_extract_split_shr_xprod
  | 100 : lrust_typing.

(* Merging is also tried after everything, except
   [tctx_extract_elt_further]. Moreover, it is placed in a
   difference hint db. The reason is that it can make the proof search
   diverge if the type is an evar.
*)
Global Hint Resolve tctx_extract_merge_own_prod tctx_extract_merge_own_xprod
  | 60 : lrust_typing_merge.
