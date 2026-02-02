From lrust.typing Require Export type.
From lrust.typing Require Import type_context programs array_util
  array int own shr_bor uniq_bor product product_split.
Set Default Proof Using "Type".

Implicit Type 𝔄: syn_type.

Section array_idx.
  Context `{!typeG Σ}.

  (** * Owning Pointers *)

  Definition own_split_array_tctx {𝔄} (p: path) (k: nat) (ty: type 𝔄) (n: nat) (i0: nat):
    tctx (replicate n (𝔄, false)) :=
      plist_to_hlist (vec_to_plist (fun_to_vec (λ i, p +ₗ[ty] (Nat.tail_add i i0) ◁ own_ptr k ty))).

  Lemma own_split_array_tctx_S {𝔄} p k (ty: type 𝔄) n i0 :
    tctx_equiv (own_split_array_tctx (p +ₗ #ty.(ty_size)) k ty n i0)
               (own_split_array_tctx p k ty n (S i0)).
  Proof.
    apply get_tctx_equiv=> ? vπl. move: p i0. induction n as [|n IH]; [done|]=> p i0.
    case vπl=>/= ??. f_equiv; [|apply (IH _ _ (S i0))].
    rewrite tctx_elt_interp_hasty_path; [done|]=>/=. case (eval_path p)=>//.
    intros [[]|]=>//. rewrite shift_loc_assoc. do 4 f_equal. lia.
  Qed.

  Lemma tctx_split_own_array {𝔄} k (ty: type 𝔄) n p E L :
    tctx_incl E L +[p ◁ own_ptr k [ty;^ n]] (own_split_array_tctx p k ty n 0)
      (λ π post '-[al], post (vec_to_plist al)).
  Proof.
    unfold own_split_array_tctx. revert p. induction n as [|n IH].
    { move=> ?. eapply tctx_incl_ext; [by apply tctx_incl_resolve_head|]=>/= ??[v[]].
      by inv_vec v. }
    move=>/= p. eapply tctx_incl_ext.
    { eapply tctx_incl_trans;
        [by eapply subtype_tctx_incl; eapply own_subtype, proj1, array_succ_prod|].
      eapply tctx_incl_trans; [by eapply tctx_split_own_prod|]. apply tctx_incl_tail.
      eapply (tctx_incl_trans _ (const id)); [by apply IH|].
      eapply proj1, own_split_array_tctx_S. }
    move=>/= ??[v[]]. by inv_vec v.
  Qed.

  Lemma tctx_extract_split_own_array {𝔄b 𝔄' 𝔅l ℭl} (t: tctx_elt 𝔄b) k
      (ty: type 𝔄') n (T: tctx 𝔅l) (T': tctx ℭl) tr p E L :
    tctx_extract_elt E L t (own_split_array_tctx p k ty n 0) T' tr →
    tctx_extract_elt E L t (p ◁ own_ptr k [ty;^ n] +:: T) (T' h++ T) (λ π post
      '(al -:: bl), tr π (λ '(a -:: cl), post (a -:: cl -++ bl)) (vec_to_plist al)).
  Proof.
    move=> Extr. eapply tctx_incl_ext.
    { eapply (tctx_incl_frame_r +[_] (_ +:: _)).
      eapply tctx_incl_trans; by [apply tctx_split_own_array|]. }
    destruct Extr as [Htr _]=>/= ??[??]. apply Htr; [ done |]. by case.
  Qed.

  Lemma tctx_merge_own_array {𝔄} k (ty: type 𝔄) n p E L :
    tctx_incl E L (own_split_array_tctx p k ty (S n) 0) +[p ◁ own_ptr k [ty;^ S n]]
      (λ _ post al, post -[plist_to_vec al]).
  Proof.
    move: p. elim: n.
    { move=> ?. eapply tctx_incl_ext.
      { eapply tctx_incl_trans; [by apply tctx_of_shift_loc_0|].
        eapply subtype_tctx_incl, own_subtype, proj2, array_one. }
      by move=> ??[?[]]. }
    move=>/= ? IH ?. eapply tctx_incl_ext.
    { eapply tctx_incl_trans;
        [|by eapply subtype_tctx_incl, own_subtype, proj2, array_succ_prod].
      eapply tctx_incl_trans; [|by eapply tctx_merge_own_prod].
      unfold own_split_array_tctx. simpl.
      apply tctx_incl_tail. eapply tctx_incl_trans; [|by apply IH].
      apply (tctx_incl_app +[_] +[_]);  [|by eapply proj2, own_split_array_tctx_S].
      rewrite /compose /= Nat2Z.inj_add. eapply proj2, tctx_shift_loc_assoc. }
    by move=>/= ??[?[??]].
  Qed.

  Lemma tctx_extract_merge_own_array {𝔄 𝔅l ℭl} k (ty: type 𝔄) n
    (T: tctx 𝔅l) (T': tctx ℭl) tr p E L :
    tctx_extract_ctx E L (own_split_array_tctx p k ty (S n) 0) T T' tr →
    tctx_extract_elt E L (p ◁ own_ptr k [ty;^ S n]) T T' (λ π post, tr π
      (λ acl, let '(al, cl) := psep acl in post (plist_to_vec al -:: cl))).
  Proof.
    move=> ?. eapply tctx_incl_ext.
    { eapply tctx_incl_trans; [done|].
      apply (tctx_incl_frame_r _ +[_]), tctx_merge_own_array. }
    done.
  Qed.

  (** * Shared References *)

  Lemma tctx_idx_shr_array {𝔄 𝔅l} (ty: type 𝔄) n κ p (i: fin n) (T: tctx 𝔅l) E L :
    tctx_incl E L (p ◁ &shr{κ} [ty;^ n] +:: T)
      (p +ₗ[ty] i ◁ &shr{κ} ty +:: T)
      (λ _ post '(al -:: bl), post (al !!! i -:: bl)).
  Proof.
    split; [by intros ?????? [??]|].
    iIntros (??[??]?) "_ _ _ $ [p T] Obs !>". iExists (_-::_).
    iFrame "Obs T". iDestruct "p" as ([[]|][|]Ev) "[⧖ ?]"=>//=. iExists _, _.
    iSplit; [by rewrite/= Ev|]. iFrame "⧖". by rewrite big_sepL_vlookup.
  Qed.

  Lemma tctx_extract_idx_shr_array {𝔄 𝔅l} (ty: type 𝔄)
      n κ p (i: fin n) (T: tctx 𝔅l) E L :
    tctx_extract_elt E L (p +ₗ #(i * ty.(ty_size))%nat ◁ &shr{κ} ty)
      (p ◁ &shr{κ} [ty;^ n] +:: T) (p ◁ &shr{κ} [ty;^ n] +:: T)
      (λ _ post '(al -:: bl), post (al !!! i -:: al -:: bl)).
  Proof.
    eapply tctx_incl_ext.
    { eapply tctx_incl_trans; [apply copy_tctx_incl, _|apply tctx_idx_shr_array]. }
    done.
  Qed.

  (* The precondition requires that the index is within bounds *)
  Lemma type_idx_shr_array_instr {𝔄} (ty: type 𝔄) n κ p q E L :
    typed_instr_ty E L +[p ◁ &shr{κ} [ty;^ n]; q ◁ int]
      (p +ₗ q * #ty.(ty_size)) (&shr{κ} ty)
      (λ _ post '-[al; z], ∃i: fin n, z = i ∧ post (al !!! i)).
  Proof.
    iIntros (??(vπ &?&[])) "_ _ PROPH _ $$ (p & q &_) #Obs".
    wp_apply (wp_hasty with "p"). iIntros ([[]|][|]) "_ ⧖ ? //".
    wp_apply (wp_hasty with "q"). iIntros "%% _ _" ([=->])=>/=.
    iMod (proph_obs_sat with "PROPH Obs") as %(?& i &->&_); [done|].
    do 2 wp_op. iExists -[(.!!! i) vπ]. iSplit; last first.
    { iApply proph_obs_impl; [|done]=>/= ?[?[Eq +]].
      do 2 apply (inj _) in Eq. by rewrite Eq. }
    iSplit; [|done]. iExists _, _. do 2 (iSplit; [done|]).
    by rewrite/= -Nat2Z.inj_mul big_sepL_vlookup.
  Qed.

  Lemma type_idx_shr_array {𝔄 𝔄l 𝔅l ℭ} (ty: type 𝔄) n κ p q
        (T: tctx 𝔄l) (T': tctx 𝔅l) trx tr x e E L (C: cctx ℭ) :
    Closed (x :b: []) e →
    tctx_extract_ctx E L +[p ◁ &shr{κ} [ty;^ n]; q ◁ int] T T' trx →
    (∀v: val, typed_body E L C (v ◁ &shr{κ} ty +:: T') (subst' x v e) tr) -∗
    typed_body E L C T (let: x := p +ₗ q * #ty.(ty_size) in e) (λ π, (trx π) ∘
      (λ post '(al -:: z -:: bl), ∃i: fin n, z = i ∧ tr π post (al !!! i -:: bl)))%type.
  Proof.
    iIntros (? Extr) "?".
    iApply type_let; [by apply type_idx_shr_array_instr|solve_typing| |done].
    destruct Extr as [Htrx _]=>??. apply Htrx; [ done |]. by case=> ?[??].
  Qed.

  (** * Unique References *)

  Definition uniq_split_array_tctx {𝔄} (p: path) (κ: lft) (ty: type 𝔄) (n: nat) (i0: nat):
    tctx (replicate n ((𝔄 * proph_varₛ)%ST, false)) :=
      plist_to_hlist (vec_to_plist (fun_to_vec (λ i, p +ₗ[ty] (Nat.tail_add i0 i) ◁ &uniq{κ} ty))).

  Lemma tctx_split_uniq_array {𝔄} (ty: type 𝔄) n κ p E L :
    lctx_lft_alive E L κ →
    tctx_incl E L +[p ◁ &uniq{κ} [ty;^ n]] (uniq_split_array_tctx p κ ty n 0)
      (λ π post '-[(al, ξ)],
        (∀ i: fin n, read_proph (Proj ξ i) π = @read_proph ξ (vecₛ 𝔄 n) π !!! i) →
        post (vec_to_plist (vzip al (fun_to_vec (λ i, Proj ξ i))))).
  Proof.
    intros Alv. split.
    { intros ??????[[??][]]. set_solver. }
    iIntros (??[[xl ξ][]]?) "#LFT #PROPH E L [p _] Obs".
    iMod (Alv with "E L") as (?) "[κ ToL]"; [done|].
    iDestruct "p" as ([[]|]? Ev) "[_ [#In uniq]]"=>//.
    iDestruct "uniq" as (??? Htyξ) "[ξVo ξBor]". simpl in Htyξ.
    iMod (bor_acc_cons with "LFT ξBor κ") as "[(%&% & >#⧖ & ξPc & ↦ty) ToBor]"; [done|].
    iMod (uniq_strip_later with "ξVo ξPc") as (<-%const_inj <-) "[ξVo ξPc]".
    iMod (uniq_split n with "PROPH ξVo ξPc") as "[VoPc ToξPc]"; [done|].
    set i0 := 0%nat.
    assert (Htyξi: forall i: fin n, pv_ty (Proj ξ (Nat.tail_add i0 i)) = 𝔄).
    { intros i. rewrite /= -Htyξ /= decide_True_pi; [apply fin_to_nat_lt|done]. }
    iAssert (∃ γl, [∗ nat] i < n,
         .VO[γl !!! i] (const (xl !!! i)) d' ∗ .PC[γl !!! i] (Proj ξ (Nat.tail_add i0 i)) (const (xl !!! i)) d')%I
      with "[VoPc]" as (γl) "VoPc".
    { rewrite -(vec_to_list_to_vec (replicate _ ())) exists_big_sepL.
      iDestruct "VoPc" as (γl) "VoPc". rewrite big_sepL_big_sepN.
      setoid_rewrite vlookup_zip_with. simpl fst. revert γl. rewrite length_replicate=>γl.
      iExists γl. iApply (big_sepN_impl with "VoPc"). iIntros "!> %i /=".
      rewrite decide_True_pi; [apply fin_to_nat_lt|]=>?. rewrite nat_to_fin_to_nat. auto. }
    rewrite big_sepN_sep. iDestruct "VoPc" as "[Vo Pc]".
    change (uniq_split_array_tctx p κ ty n 0) with (ptr_offsets tyl off0).
    set InBor :=  ([∗ nat] i < n, ∃ v d, ⧖(S d) ∗ .PC[γl !!! i] (Proj ξ (Nat.tail_add i0 i)) (const v) d ∗
                      (l +ₗ[ty] (Nat.tail_add i0 i)) ↦∗: ty_own ty v d tid)%I.
    iMod ("ToBor" $! InBor with "[ToξPc] [↦ty Pc]") as "[Bor κ]"; last first.
    - iMod ("ToL" with "κ") as "$".
      iDestruct (proph_obs_impl with "Obs") as "$".
      { intros π Hπ. apply Hπ. intros i. by rewrite read_proph_vlookup. }
      change (λ i: fin n, Proj ξ i) with (λ i: fin n, Proj ξ (Nat.tail_add i0 i)).
      clear γ post Htyξ. clearbody i0. subst InBor.
      iInduction n as [|n] "IH" forall (i0 Htyξi)=>//=. inv_vec xl=>x xl. inv_vec γl=>γ γl.
      simpl. iDestruct "Vo" as "[Vo Vos]". iMod (bor_sep with "LFT Bor") as "[Bor Bors]"; [done|].
      iMod ("IH" $! xl γl (S i0) with "[%] In Vos Bors") as "$".
      { intros i. apply (Htyξi (FS i)). }
      rewrite tctx_hasty_val'; [|by rewrite /= Ev]. iFrame "⧖ In ∗". rewrite (Htyξi Fin.F1). auto.
    - iNext. iClear (γ Htyξ Htyξi post) "In". replace l with (l +ₗ[ty] i0) by apply shift_loc_0.
      clearbody i0. subst InBor. iInduction n as [|n] "IH" forall (i0)=>//. simpl in xl. inv_vec xl=>x xl. inv_vec γl=>γ γl.
      iDestruct "↦ty" as (vl) "(↦ & %v' & %Hv' & ty)". subst vl. inv_vec v'=>v' v'l.
      simpl. iFrame "⧖". iDestruct "ty" as "[ty0 ty]". iDestruct (ty_size_eq with "ty0") as %EQlv'. iFrame "ty0".
      iDestruct "Pc" as "[$ Pc]". rewrite heap_mapsto_vec_app (Nat.tail_add_spec i0 0) right_id EQlv' shift_loc_assoc.
      iDestruct "↦" as "[$ ↦]". iApply ("IH" $! _ _ (S _) with "[↦ $ty] Pc").
      replace ((i0 * ty_size ty)%nat + ty_size ty) with ((S i0 * ty_size ty)%nat:Z) by lia. by iFrame.
    - iIntros "!> Bor !>!>".
      iAssert (∃ (yl: vec 𝔄 n) (d: nat),
                  ⧖(S d) ∗ (l +ₗ[ty] i0) ↦∗: ty_own ([ty;^ n]) yl d tid ∗
                  ([∗ nat] i < n, read_proph (Proj ξ (Nat.tail_add i0 i)) :== const (yl !!! i)))%I
          with "[Bor]" as (yl d'') "($ & tyl & Eqz)".
      { iClear (γ post Htyξ) "In". clearbody i0. subst InBor. clear xl.
        iInduction n as [|n] "IH" forall (i0 Htyξi).
        { iFrame "⧖". iExists [#]. iSplitL; [iExists []; rewrite heap_mapsto_vec_nil=>//|done].
          iSplit; [done|]. iExists [#]. auto. }
        simpl in γl. inv_vec γl=>γ γl.
        iDestruct "Bor" as "[(%y & %d1 & ⧖1 & Pc & %wl1 & ↦1 & ty) Bors]".
        iDestruct ("IH" $! γl (S i0) with "[%] Bors") as (yl d2) "(⧖2 & (%wl2 & ↦2 & %wll&->& tyl) & Eqz)".
        { intros i. apply (Htyξi (FS i)). }
        iClear "IH". iCombine "↦1 ↦2" as "↦". iDestruct (ty_size_eq with "ty") as %EQw1.
        iExists (_ ::: _), (d1 `max` d2)%nat. iCombine "⧖1 ⧖2" as "$". iFrame "Eqz".
        iDestruct (proph_ctrl_eqz with "PROPH Pc") as "$"; [apply (Htyξi Fin.F1)|].
        rewrite (Nat.tail_add_spec i0 0) right_id -EQw1.
        replace (S i0 * length wl1)%nat with (i0 * length wl1 + length wl1)%nat by lia.
        rewrite /= -shift_loc_assoc_nat -heap_mapsto_vec_app. iFrame "↦".
        iExists (_ ::: _). simpl. iSplitR=>//. iSplitL "ty"; [iApply (ty_own_depth_mono with "ty"); lia|].
        iApply (big_sepL_impl with "tyl"). iIntros (???). iApply ty_own_depth_mono. lia. }
      rewrite shift_loc_0 /=. iFrame "tyl". iApply "ToξPc". subst i0.
      rewrite /read_proph /=. generalize (get ξ). rewrite -Htyξ /proj_syn_type=>read.
      rewrite decide_True_pi /=. iClear "In ⧖". clear. iInduction n as [|n] "IH".
      { inv_vec yl. iApply proph_eqz_eq; [done| |iApply proph_eqz_refl]. fun_ext=>π. inv_vec (read π)=>//. }
      inv_vec yl=>y yl. simpl. iDestruct "Eqz" as "[Eqz1 Eqz2]".
      assert (∀ A, @Inj2 A (vec A n) _ eq eq eq (λ h, vcons h)).
      { intros ?????. apply Vector.cons_inj. }
      iApply proph_eqz_eq; [|done|iApply (proph_eqz_constr2 (λ h, vcons h) (vhd ∘ read) (vtl ∘ read) with "[Eqz1] [Eqz2]")].
      { fun_ext=>?. symmetry. apply surjective_vcons. }
      + rewrite /= decide_True_pi /=. iApply proph_eqz_eq; [|done|iFrame].
        fun_ext=>π. unfold compose. by inv_vec (read π).
      + iApply "IH". iClear "IH". iApply (big_sepN_impl with "Eqz2"). iIntros (i) "!> H".
        iApply proph_eqz_eq; [|done..]. fun_ext=>π.
        pose proof (fin_to_nat_lt i).
        rewrite (decide_True_pi (P:=S i < S n)%nat); [simpl; lia|]. intros ?.
        rewrite (decide_True_pi (P:=i < n)%nat) nat_to_fin_to_nat (decide_True_pi eq_refl) /=
          nat_to_fin_to_nat. by inv_vec (read π).
  Qed.

  Lemma tctx_extract_split_uniq_array {𝔄 𝔅 ℭl 𝔇l} (t: tctx_elt (𝔄, false)) κ
      (ty: type 𝔅) n (T: tctx ℭl) (T': tctx 𝔇l) tr p E L :
    lctx_lft_alive E L κ →
    tctx_extract_elt E L t (uniq_split_array_tctx p κ ty n 0) T' tr →
    tctx_extract_elt E L t (p ◁ &uniq{κ} [ty;^ n] +:: T) (T' h++ T)
      (λ π post '((al, ξ) -:: bl),
          (∀ i: fin n, read_proph (Proj ξ i) π = @read_proph ξ (vecₛ 𝔅 n) π !!! i) →
          tr π (λ al, post (al -++ bl)) (vec_to_plist (vzip al (fun_to_vec (λ i, Proj ξ i))))).
  Proof.
    move=> ? Extr. eapply tctx_incl_ext.
    - eapply (tctx_incl_frame_r +[_] (_ +:: _)).
      eapply tctx_incl_trans; by [apply tctx_split_uniq_array|].
    - intros ??[[??]?]. by apply Morphisms_Prop.iff_iff_iff_impl_morphism.
  Qed.

  Lemma type_idx_uniq_array_instr {𝔄} (ty: type 𝔄) n κ p q E L :
    lctx_lft_alive E L κ →
    typed_instr_ty E L +[p ◁ &uniq{κ} [ty;^ n]; q ◁ int]
      (p +ₗ q * #ty.(ty_size)) (&uniq{κ} ty)
      (λ π post '-[(al, ξ); z], ∃k: fin n, z = k ∧
        (@read_proph ξ (vecₛ _ _) π = vinsert k (read_proph (Proj ξ k) π) al →
        post (al !!! k, Proj ξ k))).
  Proof.
    iIntros (Alv ?? ([xl ξ] & ? &[])) "#LFT #TIME #PROPH E $ L (p & q &_) #Obs".
    wp_apply (wp_hasty with "p"). iIntros ([[]|]?) "_ _ [#In uniq] //".
    wp_apply (wp_hasty with "q"). iIntros "%% _ _" ([= ->]) =>/=.
    iDestruct "uniq" as (??? Htyξ) "[Vo Bor]".
    iMod (Alv with "E L") as (?) "[κ ToL]"; [done|].
    iApply wp_fupd. setoid_rewrite split_mt_array.
    iMod (bor_acc_cons with "LFT Bor κ") as "[big ToBor]"; [done|]. wp_op. wp_op.
    iDestruct "big" as (??) "(#⧖ & Pc & ↦tys)".
    iDestruct (uniq_agree with "Vo Pc") as %[<-%const_inj <-].
    iMod (proph_obs_sat with "PROPH Obs") as %[_[k[->_]]]; [done|].
    iMod (uniq_split n with "PROPH Vo Pc") as "[VoPc' ToξPc]"; [done|].
    set i0 := 0%nat.
    assert (Htyξi: forall i: fin n, pv_ty (Proj ξ (Nat.tail_add i0 i)) = 𝔄).
    { intros i. rewrite /= -Htyξ /= decide_True_pi; [apply fin_to_nat_lt|done]. }
    iAssert (∃ γl: vec _ _,
               ([∗ nat] i < n, ⌜Nat.tail_add i0 i ≠ k⌝ → .PC[γl !!! i] (Proj ξ (Nat.tail_add i0 i)) (const (xl !!! i)) d')
                 ∗ (∀ i: fin n, ⌜(i0 + i)%nat = k⌝ -∗
                      .VO[γl !!! i] (const (xl !!! i)) d' ∗ .PC[γl !!! i] (Proj ξ k) (const (xl !!! i)) d')
                 ∗ ⟨π, ∀ i: fin n, Nat.tail_add i0 i ≠ k → read_proph (Proj ξ (Nat.tail_add i0 i)) π = xl !!! i⟩)%I
      with "[> VoPc']" as (γl) "(Pcs & VoPck & #Obs')".
    { rewrite [in big_sepL _ _](eq_refl: Proj ξ = λ i, Proj ξ (Nat.tail_add i0 i)).
      generalize (fin_to_nat k). clear k. intros k. clearbody i0. iClear (Htyξ γ) "Obs".
      iInduction n as [|n] "IH" forall (xl i0 Htyξi).
      - iModIntro. iExists [# ]. iSplit; [done|]. iSplit; [iIntros (i); inv_fin i|].
        iApply proph_obs_true. iIntros (? i). inv_fin i.
      - inv_vec xl=>x xl. simpl. iDestruct "VoPc'" as "[(%γ & Vo & Pc) VoPc']".
        iMod ("IH" $! xl (S i0) with "[%] [VoPc']") as (γl) "(Pcs & VoPck & Obs)".
        { intros i. apply (Htyξi (FS i)). }
        { iApply (big_sepL_impl with "VoPc'"). setoid_rewrite lookup_replicate. iIntros (i ? [-> ?]) "!> H".
          rewrite !decide_True_pi; [lia|]=>?. rewrite Fin.of_nat_ext. iApply "H". }
        iExists (γ ::: γl). iFrame "Pcs". destruct (decide (i0 = k)) as [->|].
        + iSplitR; [|iSplitL "Vo Pc"].
          * rewrite Nat.tail_add_spec. iIntros "!>" (Hk). lia.
          * iIntros "!>" (i). inv_fin i; [|simpl; iIntros (i Hi); lia]. iFrame "Vo".
            rewrite Nat.tail_add_spec (_:k+0=k)%nat; [auto|lia].
          * iApply (proph_obs_impl with "Obs"). intros π obs i.
            inv_fin i; [rewrite Nat.tail_add_spec /=; lia|done].
        + iMod (uniq_resolve with "PROPH Vo Pc") as "[Obs0 Pc]"; [done|apply (Htyξi Fin.F1)|].
          iSplitL "Pc"; [|iSplitL "VoPck"].
          * iIntros "!>" (_). iApply "Pc".
          * iIntros "!>" (i). inv_fin i; [iIntros "/=" (?); lia|]. iIntros (i) "/= %". iApply "VoPck".
            iPureIntro. lia.
          * iCombine "Obs Obs0" as "Obs". iApply (proph_obs_impl with "Obs")=>π [Obs Obs'] i.
            inv_fin i; [done|intros i]. apply Obs. }
    iCombine "Obs' Obs" as "Obs''". iDestruct (proph_obs_impl with "Obs''") as "$".
    { simpl. intros π [Hxl [? [<-%(inj Z.of_nat)%(inj fin_to_nat) Hπ]]]. apply Hπ. apply vec_eq=>i.
      generalize (Hxl i). unfold read_proph. simpl. generalize (get ξ). rewrite -Htyξ=>vξ /=.
      rewrite (@decide_True_pi (i < n)%nat); [apply fin_to_nat_lt|]=>?.
      rewrite (@decide_True_pi (k < n)%nat); [apply fin_to_nat_lt|]=>?.
      rewrite !decide_True_pi /= !nat_to_fin_to_nat.
      destruct (decide (i = k)) as [->|Hne]; [by rewrite vlookup_insert|].
      rewrite vlookup_insert_ne; [|done]. intros A. apply A.
      contradict Hne; by apply (inj fin_to_nat). }
    iDestruct (big_sepL_vtakemiddrop k with "↦tys") as "(↦tys & ↦ty & ↦tys')".
    iDestruct ("VoPck" $! k eq_refl) as "[Vo Pc]".
    iMod ("ToBor" with "[ToξPc ↦tys ↦tys'] [↦ty Pc]") as "[Bor κ]"; last first.
    - iMod ("ToL" with "κ") as "$". rewrite -Nat2Z.inj_mul tctx_hasty_val. iFrame "Bor ⧖ In Vo".
      iSplitR; [done|iPureIntro; symmetry; apply Htyξi].
    - by iFrame.
    - iIntros "!> (%v' & %d'' & >⧖' & Pc & ↦ty) !> !>". iExists (vinsert _ _ _), (_ `max` _)%nat.
      iCombine "⧖ ⧖'" as "$". iDestruct ("ToξPc" with "[Pc]") as "$"; last first.
      + rewrite vinsert_backmid -big_sepL_vbackmid. iClear "#". iSplitL "↦tys"; [|iSplitL "↦ty"];
          iStopProof; repeat (apply ty_own_depth_mono || f_equiv || done || lia).
      + iDestruct (proph_ctrl_eqz with "PROPH Pc") as "Eqz"; [apply Htyξi|].
        iApply proph_eqz_modify; [|iApply (proph_eqz_vinsert_left with "Eqz")].
        iApply (proph_obs_impl with "Obs'"). intros π Hπ. apply vec_eq=>i. specialize (Hπ i).
        destruct (decide (i = k)) as [->|Hne].
        * by rewrite vlookup_insert read_proph_vlookup.
        * rewrite vlookup_insert_ne // -Hπ ?read_proph_vlookup //.
          contradict Hne; by apply (inj fin_to_nat).
  Qed.

  (* The precondition requires that the index is within bounds *)
  Lemma type_idx_uniq_array {𝔄 𝔄l 𝔅l ℭ} (ty: type 𝔄) n κ p q
        (T: tctx 𝔄l) (T': tctx 𝔅l) trx tr x e E L (C: cctx ℭ) :
    Closed (x :b: []) e →
    tctx_extract_ctx E L +[p ◁ &uniq{κ} [ty;^ n]; q ◁ int] T T' trx →
    lctx_lft_alive E L κ →
    (∀v: val, typed_body E L C (v ◁ &uniq{κ} ty +:: T') (subst' x v e) tr) -∗
    typed_body E L C T (let: x := p +ₗ q * #ty.(ty_size) in e) (λ π, (trx π) ∘
      (λ post '((al, ξ) -:: z -:: bl), ∃k: fin n, z = k ∧
          (@read_proph ξ (vecₛ _ _) π = vinsert k (read_proph (Proj ξ k) π) al →
          tr π post ((al !!! k, Proj ξ k) -:: bl))))%type.
  Proof.
    iIntros (? Ex ?) "?".
    iApply type_let; [by apply type_idx_uniq_array_instr|solve_typing| |done].
    move: Ex=> [Htrx _]??. apply Htrx; [ done |]. by case=> [?[??]].
  Qed.
End array_idx.

Global Hint Resolve tctx_extract_split_own_array
  tctx_extract_idx_shr_array tctx_extract_split_uniq_array | 5 : lrust_typing.
Global Hint Resolve tctx_extract_merge_own_array | 60 : lrust_typing_merge.
