From lrust.typing Require Export uniq_bor shr_bor own uniq_util.
From lrust.typing Require Import lft_contexts type_context programs.
Set Default Proof Using "Type".

(** The rules for borrowing and derferencing borrowed non-Copy pointers are in
  a separate file so make sure that own.v and uniq_bor.v can be compiled
  concurrently. *)

Section borrow.
  Context `{!typeG Σ}.

  Global Instance equiv_option (T: Type): Equiv T → Equiv (option T) :=
    fun _ o1 o2 =>
      match o1, o2 with
      | Some x1, Some x2 => x1 ≡ x2
      | _, _ => False
      end.

  Lemma tctx_borrow {𝔄} E L p n (ty: type 𝔄) κ:
    elctx_sat E L (ty_outlives_E ty κ) →
    tctx_incl E L +[p ◁ own_ptr n ty] +[p ◁ &uniq{κ} ty; p ◁{κ} own_ptr n ty]
      (λ _ post '-[a], ∀ ξ, post -[(a, ξ); read_proph ξ]).
  Proof.
    intros Out. split.
    { intros ?? Eq ?? Eq' [?[]].
      apply forall_proper; intros ?.
      by rewrite Eq'. }

    iIntros (??[v[]]?) "#LFT #PROPH #E L [p _] Obs".
    iDestruct "p" as ([[]|][|]?) "[#⧖ own]"=>//.
    iDestruct "own" as "[(%& >↦ & ty) †]". iDestruct (Out with "L E") as "#Out".
    iDestruct (elctx_interp_ty_outlives_E with "Out") as "#?".
    iMod (uniq_intro (const v) with "PROPH") as (ξ γ ?) "[Vo Pc]"; [done|]. simpl in *; subst.
    iMod (bor_create ⊤ κ (∃v' d, ⧖(S d) ∗ .PC[γ] ξ (const v') d ∗
      _ ↦∗: ty.(ty_own) v' d _)%I with "LFT [↦ ty Pc]") as "[Bor Toty]"; [done| |].
    { iExists _, _. iFrame "Pc ⧖". iExists _. iFrame. }

    iExists -[(v, ξ); (λ π, read_proph ξ π)].
    rewrite/= right_id. iFrame "L". iModIntro.
    iSplitR "Obs".
    2: { iApply proph_obs_impl; [| done ]. by intros. }

    iSplitL "Vo Bor".
    - iExists _, _. do 2 (iSplit; [done|]). iFrame "#". iExists _. by iFrame.
    - iExists _. iSplit; [done|]. iIntros "†κ".
      iMod ("Toty" with "†κ") as (??) "(>⧖' & Pc & ↦ty)". iExists _.
      iFrame "⧖' ↦ty †". iIntros "!>!>".
      iDestruct (proph_ctrl_eqz with "PROPH Pc") as "Eqz"; [done|].
      iMod ("Eqz" $! _ _ q with "[] [//]") as "[Eqz _]".
      { by iPureIntro; split. }
      by iApply proph_obs_impl; [| done ].
  Qed.

  Lemma tctx_extract_hasty_borrow {𝔄 𝔅 ℭl} E L p n
      (ty : type 𝔄) (ty' : type 𝔅) κ (T : tctx ℭl) f:
    subtype E L ty' ty f →
    elctx_sat E L (ty_outlives_E ty κ) →
    tctx_extract_elt E L (p ◁ &uniq{κ}ty) (p ◁ own_ptr n ty' +:: T)
      (p ◁{κ} own_ptr n ty +:: T)
      (λ _ post '(b -:: bs), ∀ ξ, post ((f b, ξ) -:: read_proph ξ -:: bs)).
  Proof.
    intros. eapply tctx_incl_impl.
    - eapply tctx_incl_trans; [by eapply subtype_tctx_incl, own_subtype|].
      eapply (tctx_incl_frame_r +[_] +[_; _]). by eapply tctx_borrow.
    - done.
    - intros ?? Eq ?? Eq' [??].
      apply forall_proper; intros ?.
      by rewrite Eq'.
  Qed.

  Lemma type_share_instr {𝔄} p κ (ty : type 𝔄) E L :
    lctx_lft_alive E L κ →
    typed_instr E L +[p ◁ &uniq{κ}ty] Share (const +[p ◁ &shr{κ} ty])
      (λ π post '-[(a, ξ)], read_proph ξ π = a -> post -[a]).
  Proof.
    iIntros (Hκ ?? [[v ξ] []]) "#LFT #TIME #PROPH #HE $ HL [Huniq _] Hproph".
    iMod (Hκ with "HE HL") as (q) "[[Htok1 Htok2] Hclose]"; [done..|].
    iDestruct "Huniq" as ([[]|] [|d]) "(% & _ & [#? H]) /="; try done;
      iDestruct "H" as (?) "(% & % & % & Hvo & Huniq)"; try lia.
    iMod (bor_exists_tok with "LFT Huniq Htok1") as (v') "[Huniq Htok1]"; [done|].
    iMod (bor_exists_tok with "LFT Huniq Htok1") as (d'') "[Huniq Htok1]"; [done|].
    iMod (bor_acc with "LFT Huniq Htok1") as "[(>#Hd'' & Hpc & Hown) Hclose']"; [done|].
    iDestruct "Hown" as (?) "[H↦ Hown]". wp_seq.
    iDestruct (uniq_agree with "Hvo Hpc") as %[<-%const_inj <-].
    iMod (uniq_resolve with "PROPH Hvo Hpc") as "(Hobs & Hpc)"; [ done.. |].
    iMod ("Hclose'" with "[H↦ Hown Hpc]") as "[Huniq Htok2']"; first by iFrame "#∗".
    do 2 (iMod (bor_sep with "LFT Huniq") as "[_ Huniq]"; [done|]).
    iDestruct (ty.(ty_share) with "LFT [$] Huniq Htok2") as "Hshr"; [done|]. wp_seq.
    iApply (wp_step_fupdN_persistent_time_receipt _ _ ∅ with "TIME Hd'' [Hshr]"); [ done.. | |].
    { iApply step_fupdN_with_emp.
      iApply (fupd_step_fupdN_fupd_mask_mono with "Hshr"); done. }
    wp_seq. iIntros "[Hshr Htok1]". iMod ("Hclose" with "[$Htok1 $Htok2']") as "$".
    iExists -[_]. rewrite /= right_id. iSplitR "Hobs Hproph".
    - iExists _, _. by iFrame "# % Hshr".
    - iCombine "Hobs Hproph" as "Hobs". iApply proph_obs_impl; [|done]=>/= ?. by intuition.
  Qed.

  Lemma type_share {𝔄 𝔅l ℭl 𝔇} p κ (ty: type 𝔄) (T: tctx 𝔅l) (T' : tctx ℭl)
    trx tr e E L (C: cctx 𝔇) :
    Closed [] e → tctx_extract_ctx E L +[p ◁ &uniq{κ} ty] T T' trx →
    lctx_lft_alive E L κ →
    typed_body E L C (p ◁ &shr{κ} ty +:: T') e tr -∗
    typed_body E L C T (Share;; e) (λ π, (trx π) ∘
      (λ post '((a, ξ) -:: bl),
        read_proph ξ π = a → tr π post (a -:: bl)))%type.
  Proof.
    iIntros (? Extr ?) "?".
    iApply type_seq; [by eapply type_share_instr|solve_typing| |done].
    destruct Extr as [Htrx _]=>??. apply Htrx; [ done |]. by case.
  Qed.

  Lemma tctx_reborrow_uniq {𝔄} E L p (ty: type 𝔄) κ κ' :
    lctx_lft_incl E L κ' κ →
    tctx_incl E L +[p ◁ &uniq{κ} ty] +[p ◁ &uniq{κ'} ty; p ◁{κ'} &uniq{κ} ty]
      (λ _ post '-[(a, ξ)], ∀ ξ', post -[(a, ξ'); (λ π, (read_proph ξ' π, ξ))]).
  Proof.
    intros κκ'. split.
    { intros ?????? [[??][]]. apply forall_proper. set_solver. }
    iIntros (??[[v ξ][]]?) "#LFT #PROPH E L [p _] Obs".
    iDestruct (κκ' with "L E") as "#κ⊑κ'". iFrame "L".
    iDestruct "p" as ([[]|]??) "[⧖ [#In uniq]]"=>//.

    iDestruct "uniq" as (? Le γ ?) "[ξVo ξBor]".
    move: Le=> /succ_le[?[->?]].
    iMod (rebor with "LFT κ⊑κ' ξBor") as "[ξBor ToξBor]"; [done|].
    iMod (uniq_intro (const v) with "PROPH") as (ζ γ' ?) "(ζVo & ζPc)"; [done|]. subst.

    iMod (bor_create _ κ' (∃v' d', .VO[γ] (const v') d' ∗ ⧖(S d') ∗ .PC[γ'] ζ (const v') d')%I
      with "LFT [⧖ ξVo ζPc]") as "[ζBor ToζBig]"; [done| |].
    { iExists _, _. iFrame "ξVo ζPc". iApply persistent_time_receipt_mono; [|done]. lia. }
    iMod (bor_combine with "LFT ξBor ζBor") as "Bor"; [done|].

    iExists -[(v, ζ); λ π, (read_proph ζ π, ξ)].
    iSplitR "Obs"; last first.
    { iApply (proph_obs_impl with "Obs") => /= ? Imp. apply Imp. }

    iMod (bor_acc_atomic_cons with "LFT Bor") as
      "[[[ξBig ζBig] ToBor]|[#†κ' TolftN]]"; [done| |]; last first.
    { iMod "TolftN" as "_". iMod ("ToξBor" with "†κ'").
      iMod ("ToζBig" with "†κ'") as (??) "(>ξVo & >#⧖ & ζPc)".
      iMod (uniq_strip_later with "ζVo ζPc") as (<-<-) "[ζVo ζPc]". iSplitL "ζVo".
      - iExists _, _. iFrame "⧖". iSplitR; [done|].
        iSplitR; [by iApply lft_incl_trans|]. iExists _. iFrame "ζVo".
        iSplitR; [done|]. iSplitR; [done|]. by iApply bor_fake.
      - iModIntro. iSplitL; [|done]. iExists _. iSplit; [done|]. iIntros "_!>".
        iExists _, _. iFrame "⧖". iSplitL "ζPc"; last first.
        { iFrame "In". iExists _. auto with iFrame.  }
        iNext. iDestruct (proph_ctrl_eqz with "PROPH ζPc") as "Eqz"; [done|].
        iMod ("Eqz" $! _ _ q with "[] [//]") as "[Eqz _]".
        { by iPureIntro; split. }
        iApply proph_obs_impl; [| done ].
        intros ??. by f_equal. }
    iDestruct "ξBig" as (??) "(>#⧖ & ξPc & ↦ty)".
    iDestruct "ζBig" as (??) "(>ξVo & _ & ζPc)".
    iMod (uniq_strip_later with "ξVo ξPc") as (->%const_inj <-) "[ξVo ξPc]".
    iMod (uniq_strip_later with "ζVo ζPc") as (->%const_inj <-) "[ζVo ζPc]".
    iMod ("ToBor" $! (∃ v' d', ⧖(S d') ∗ .PC[γ'] ζ (const v') d' ∗
      l ↦∗: ty.(ty_own) v' d' tid)%I with "[ξVo ξPc] [ζPc ↦ty]") as "ζBor".
    { iIntros "!> (%&% & #? & ζPc & ↦ty)".
      iMod (uniq_update with "ξVo ξPc") as "[ξVo ξPc]". auto with iFrame. }
    { iNext. iExists _, _. by iFrame. }
    iModIntro. iSplitL "ζVo ζBor"; [|iSplitL; [|done]].
    { iExists _, _. iSplit; [done|]. iFrame "⧖".
      iSplitR; [by iApply lft_incl_trans|]. by iFrame. }
    iExists _. iSplit; [done|]. iIntros "#†κ'". iMod ("ToξBor" with "†κ'") as "ξBor".
    iMod ("ToζBig" with "†κ'") as (v'' ?) "(>ξVo & >⧖' & ζPc)". iModIntro.
    iExists (v'', ξ), _. iFrame "⧖' In". iSplitL "ζPc".
    - iNext. iDestruct (proph_ctrl_eqz with "PROPH ζPc") as "Eqz"; [done|].
      iMod ("Eqz" $! _ _ q with "[] [//]") as "[Eqz _]".
      { by iPureIntro; split. }
      iApply proph_obs_impl; [| done ].
      intros ??. by f_equal.
    - by iFrame.
  Qed.

  Lemma tctx_extract_hasty_reborrow {𝔄 𝔅l} (ty ty': type 𝔄) κ κ' (T: tctx 𝔅l) E L p :
    lctx_lft_incl E L κ' κ → eqtype E L ty ty' id id →
    tctx_extract_elt E L (p ◁ &uniq{κ'} ty) (p ◁ &uniq{κ} ty' +:: T)
      (p ◁{κ'} &uniq{κ} ty' +:: T) (λ π post '((a, ξ) -:: bl),
        ∀ ξ', post ((a, ξ') -:: (λ π, (read_proph ξ' π, ξ)) -:: bl)).
  Proof.
    move=> ??. eapply tctx_incl_impl.
    - apply (tctx_incl_frame_r +[_] +[_;_]).
      eapply tctx_incl_trans; [by apply tctx_reborrow_uniq|].
      by apply subtype_tctx_incl, uniq_subtype, eqtype_symm.
    - by move=>/= ??[[??]?].
    - intros ?????? [[??]?]. apply forall_proper. set_solver.
  Qed.

  Lemma type_deref_uniq_own_instr {𝔄} κ p n (ty: type 𝔄) E L :
    lctx_lft_alive E L κ →
    typed_instr_ty E L +[p ◁ &uniq{κ} (own_ptr n ty)]
        (!p) (&uniq{κ} ty) (λ π post '-[(a, ξ)], post (a, ξ)).
  Proof.
    iIntros (Alvκ ?? [[v ξ] []]) "#LFT #TIME #PROPH #E $ L [p _] Obs".
    iMod (Alvκ with "E L") as (q) "[κ ToL]"; [done|]. wp_apply (wp_hasty with "p").
    iIntros ([[]|] ??) "#⧖ [#? uniq]"=>//.
    iDestruct "uniq" as (?? γ ?) "[ξVo Bor]". setoid_rewrite split_mt_ptr.
    iMod (bor_acc_cons with "LFT Bor κ") as "[Body ToBor]"; [done|].
    iDestruct "Body" as (? d'') "(_ & ξPc & ↦own)".
    case d'' as [|]; [iDestruct "↦own" as ">[]"|].
    iDestruct "↦own" as (?) "(>↦ & ↦ty & †)". iApply wp_fupd.
    iApply wp_cumulative_time_receipt; [done..|]. wp_read. iIntros "⧗1".
    iDestruct (uniq_agree with "ξVo ξPc") as %[<-%const_inj ->].
    iMod (uniq_change_gname with "ξVo ξPc") as (γ') "(ξVo & ξPc & ToξPc)".
    iMod ("ToBor" with "[↦ ⧗1 † ToξPc] [↦ty ξPc]") as "[Bor κ]"; last first.
    - iExists -[(v, ξ)]. iMod ("ToL" with "κ") as "$". iFrame "Obs".
      rewrite right_id tctx_hasty_val'; [|done]. by iFrame "# ξVo Bor".
    - iFrame. iSplitR; [by iApply persistent_time_receipt_mono|].
      iClear "#". iStopProof. do 4 f_equiv. apply ty_own_depth_mono. lia.
    - iIntros "!> (%&%& >⧖' & ξPc &?)".
      iMod (cumulative_persistent_time_receipt with "TIME ⧗1 ⧖'") as "$"; [solve_ndisj|].
      iFrame. iApply ("ToξPc" with "ξPc").
  Qed.

  Lemma type_deref_uniq_own {𝔄 𝔅l ℭl 𝔇} κ x p e n (ty: type 𝔄)
    (T: tctx 𝔅l) (T': tctx ℭl) trx tr E L (C: cctx 𝔇) :
    Closed (x :b: []) e →
    tctx_extract_ctx E L +[p ◁ &uniq{κ} (own_ptr n ty)] T T' trx →
    lctx_lft_alive E L κ →
    (∀v: val, typed_body E L C (v ◁ &uniq{κ} ty +:: T') (subst' x v e) tr) -∗
    typed_body E L C T (let: x := !p in e) (λ π, (trx π) ∘
      (λ post '((a, ξ) -:: cl), tr π post ((a, ξ) -:: cl)))%type.
  Proof.
    iIntros (? Extr ?) "?".
    iApply type_let; [by eapply type_deref_uniq_own_instr|solve_typing| |done].
    destruct Extr as [Htrx _]=>??.
    apply Htrx; [ done |].
    by intros [[??]?].
  Qed.

  Lemma type_deref_shr_own_instr {𝔅} {E L} κ p n (ty : type 𝔅) :
    lctx_lft_alive E L κ →
    typed_instr_ty E L
      +[p ◁ &shr{κ} (own_ptr n ty)] (!p) (&shr{κ} ty) (λ _ post '-[a], post a).
  Proof.
    iIntros (Hκ tid ? [v []]) "#LFT #TIME #PROPH HE $ HL [Hp _] /= Hproph".
    iMod (Hκ with "HE HL") as (q) "[[Htok1 Htok2] Hclose]"; [done|].
    wp_apply (wp_hasty with "Hp"). iIntros ([[]|] [|[|depth]]) "_ #Hd Hown /="; try done.
    iDestruct "Hown" as (l') "#[H↦b #Hown]".
    iMod (frac_bor_acc with "LFT H↦b Htok1") as (q''') "[>H↦ Hclose']". done.
    iApply wp_fupd. wp_read. iMod ("Hclose'" with "[H↦]") as "Htok1"; first by auto.
    iExists -[_]. iMod ("Hclose" with "[$Htok1 $Htok2]") as "[$$]".
    rewrite right_id tctx_hasty_val' //. iFrame.
    iExists (S _). simpl. iFrame "Hown".
    iApply (persistent_time_receipt_mono with "Hd"); lia.
  Qed.

  Lemma type_deref_shr_own {𝔄 𝔅l ℭl 𝔇} κ x p e n (ty: type 𝔄)
    (T: tctx 𝔅l) (T': tctx ℭl) trx tr E L (C: cctx 𝔇) :
    Closed (x :b: []) e →
    tctx_extract_ctx E L +[p ◁ &shr{κ} (own_ptr n ty)] T T' trx →
    lctx_lft_alive E L κ →
    (∀v: val, typed_body E L C (v ◁ &shr{κ} ty +:: T') (subst' x v e) tr) -∗
    typed_body E L C T (let: x := !p in e) (λ π, (trx π) ∘ (tr π)).
  Proof.
    iIntros (? Extr ?) "?".
    iApply type_let; [by eapply type_deref_shr_own_instr|solve_typing| |done].
    destruct Extr as [Htrx _]=>??. apply Htrx; [ done |]. by case.
  Qed.

  Lemma type_deref_uniq_uniq_instr {𝔄 E L} κ κ' p (ty : type 𝔄) :
    lctx_lft_alive E L κ →
    typed_instr_ty E L +[p ◁ &uniq{κ} (&uniq{κ'}ty)] (!p) (&uniq{κ} ty)
      (λ π post '-[((v, ω), ξ)],
          (read_proph (Proj ξ 0) π, ω) = @read_proph ξ (𝔄 * proph_varₛ) π → post (v, Proj ξ 0)).
  Proof.
    iIntros (Hκ tid ? [[v ξ] []]) "/= #LFT #TIME #PROPH #HE $ HL [Hp _] #Obs".
    iMod (Hκ with "HE HL") as (q) "[κ ToL]"; first solve_ndisj.
    wp_apply (wp_hasty with "Hp").
    iIntros ([[]|] [|depth1]) "% #Hdepth1 [#Hκκ' H] //=";
      iDestruct "H" as (d' ? γ) "(%vEqξ & ξVo & Huniq)"; first lia.
    iMod (bor_acc_cons with "LFT Huniq κ") as "[big ToBor]"; [done|].
    iDestruct "big" as ([? ω] depth2) "(>#Hdepth2' & ξPc & ↦uniq)".
    rewrite split_mt_uniq_bor.
    iDestruct "↦uniq" as "(#Hκ' & %l'&%&>%& >Hl & %γ' & >% & ωVo & Bor)".
    case depth2 as [|depth2]; [lia|].
    iMod (uniq_strip_later with "ξVo ξPc") as (->%const_inj ->) "[ξVo ξPc]".
    iMod (uniq_update with "ξVo ξPc") as "[ξVo ξPc]".
    iMod ("ToBor" $! (l ↦ #l' ∗
      (∃ v' d', .VO[γ'] (const v') d' ∗ .PC[γ] ξ (const ((v', ω):(_*proph_varₛ)%ST)) (S d') ∗ ⧖ (S (S d'))) ∗
      &{κ'}(∃ v' d', ⧖(S d') ∗ .PC[γ'] ω (const v') d' ∗ l' ↦∗: ty.(ty_own) v' d' tid))%I
      with "[] [Bor Hl ωVo ξPc]") as "[Bor κ]".
    { iIntros "!> H !>!>". iDestruct "H" as "(H↦ & (%&%& ωVo & $ & $) & H)".
      rewrite split_mt_uniq_bor. auto with iFrame. }
    { iNext. iFrame "Hl Bor". iFrame. iApply (persistent_time_receipt_mono); [|done]. lia. }
    iClear "Hdepth1 Hdepth2'". clear dependent p depth1 Hκ.
    iMod (bor_sep with "LFT Bor") as "[H↦ Bor]"; [done|].
    iMod (bor_acc with "LFT H↦ κ") as "[>H↦ ToBor]"; [done|].
    iMod (bor_sep with "LFT Bor") as "[BorVoPc Bor]"; [done|].
    iMod (bor_unnest with "LFT Bor") as "Bor"; [done|].
    iApply wp_fupd. iApply wp_cumulative_time_receipt=>//. wp_read. iIntros "Ht".
    iMod "Bor". iMod ("ToBor" with "[H↦]") as "[_ κ]"; first by auto.
    iMod (bor_combine with "LFT BorVoPc [Bor]") as "Bor"; [done| |].
    { iApply (bor_shorten with "[] Bor").
      iApply lft_incl_glb; [|iApply lft_incl_refl].
      iApply lft_incl_trans; [iApply "Hκκ'" |]. iApply lft_intersect_incl_l. }
    iMod (bor_acc_cons with "LFT Bor κ") as "[(VoPc & %w & %depth3' & >#? & ωPc & Hown) ToBor]"; [done|].
    iDestruct "VoPc" as (v' ?) "(ωVo & ξPc & _)".
    iMod (uniq_strip_later with "ξVo ξPc") as ([= ->]%const_inj ->) "[ξVo ξPc]".
    iMod (uniq_split 2 with "PROPH ξVo ξPc") as "[((%γ1 & ξVo1 & ξPc1) & (%γ2 & ξVo2 & ξPc2) & _) ToξPc]"; [done|].
    iMod (uniq_resolve with "PROPH ξVo2 ξPc2") as "[#Obs' _]"; [done|by rewrite /= -vEqξ|].
    iMod (uniq_update with "ξVo1 ξPc1") as "(ξVo1 & ξPc1)".
    iMod (uniq_strip_later with "ωVo ωPc") as (<-%const_inj <-) "[ωVo ωPc]".
    iMod ("ToBor" with "[ωVo ωPc Ht ToξPc] [Hown ξPc1]") as "[Bor κ]"; last first.
    - iExists -[(v' , Proj ξ 0)]. rewrite right_id tctx_hasty_val. iFrame "Bor".
      iMod ("ToL" with "κ") as "$". iSplitL.
      + iFrame "ξVo1 #". rewrite /= -vEqξ. iSplitR; [|done].
        iApply lft_incl_trans; [done|]. iApply lft_intersect_incl_r.
      + iCombine "Obs Obs'" as "?". iApply proph_obs_impl; [|done]=>/= π.
        intros [Imp <-]. apply Imp.
        rewrite !(read_proph_get_proj ((𝔄*proph_varₛ)%ST)) //. unfold compose. by destruct (read_proph ξ π).
    - by iFrame.
    - iIntros "!> (%&%& >#Hd' & ξPc1 & $)".
      iMod (uniq_update with "ωVo ωPc") as "[$$]". iFrame "Hd'".
      iMod (cumulative_persistent_time_receipt with "TIME Ht Hd'") as "$"; [solve_ndisj|].
      iApply "ToξPc". iDestruct (proph_ctrl_eqz with "PROPH ξPc1") as "Eqz"; [by rewrite /= -vEqξ|].
      iApply proph_eqz_modify; [|iApply (proph_eqz_constr2 with "Eqz []"); iApply proph_eqz_refl].
      iApply (proph_obs_impl with "Obs'"). simpl. intros ?<-.
      rewrite !(read_proph_get_proj ((𝔄*proph_varₛ)%ST)) //. unfold compose. by destruct (read_proph ξ π).
  Qed.

  Lemma type_deref_uniq_uniq {𝔄 𝔅l ℭl 𝔇} κ κ' x p e (ty: type 𝔄)
    (T: tctx 𝔅l) (T': tctx ℭl) trx tr E L (C: cctx 𝔇) :
    Closed (x :b: []) e →
    tctx_extract_ctx E L +[p ◁ &uniq{κ} (&uniq{κ'} ty)] T T' trx →
    lctx_lft_alive E L κ → lctx_lft_incl E L κ κ' →
    (∀v: val, typed_body E L C (v ◁ &uniq{κ} ty +:: T') (subst' x v e) tr) -∗
    typed_body E L C T (let: x := !p in e) (λ π, (trx π) ∘
      (λ post '(((v, ξ), ζ) -:: cl),
          (read_proph (Proj ζ 0) π, ξ) = @read_proph ζ (𝔄 * proph_varₛ) π →
          tr π post ((v, Proj ζ 0) -:: cl))%type).
  Proof.
    iIntros. iApply typed_body_tctx_incl; [done|].
    by iApply type_let; [by eapply type_deref_uniq_uniq_instr|solve_typing| |done].
  Qed.

  Lemma type_deref_shr_uniq_instr {𝔄} {E L} κ κ' p (ty : type 𝔄) :
    lctx_lft_alive E L κ →
    typed_instr_ty E L +[p ◁ &shr{κ} (&uniq{κ'} ty)] (!p) (&shr{κ} ty)
      (λ _ post '-[(a, _)], post a).
  Proof.
    iIntros (Hκ tid ? [v []]) "#LFT #TIME #PROPH HE $ HL [Hp _] Hproph".
    iMod (Hκ with "HE HL") as (q) "[Htok Hclose]"; [done|].
    wp_apply (wp_hasty with "Hp"). iIntros ([[]|] [|[|depth]]) "% #Hdepth Hshr //".
    iDestruct "Hshr" as (l') "(H↦ & Hdep & Hshr)".
    iMod (frac_bor_acc with "LFT H↦ Htok") as (q'') "[>H↦ Hclose']"; [done|].
    iApply wp_fupd. wp_read.
    iMod ("Hclose'" with "[H↦]") as "Htok"; [done|].
    iMod ("Hclose" with "Htok") as "$". iModIntro.
    destruct v => /=. iExists -[_]. iFrame "Hproph".
    rewrite right_id tctx_hasty_val' //. iExists (S depth). iFrame "Hshr".
    iApply (persistent_time_receipt_mono with "Hdepth"). lia.
  Qed.

  Lemma type_deref_shr_uniq {𝔄 𝔅l ℭl 𝔇} κ κ' x p e (ty: type 𝔄)
    (T: tctx 𝔅l) (T': tctx ℭl) trx tr E L (C: cctx 𝔇) :
    Closed (x :b: []) e →
    tctx_extract_ctx E L +[p ◁ &shr{κ} (&uniq{κ'} ty)] T T' trx →
    lctx_lft_alive E L κ → lctx_lft_incl E L κ κ' →
    (∀v: val, typed_body E L C (v ◁ &shr{κ} ty +:: T') (subst' x v e) tr) -∗
    typed_body E L C T (let: x := !p in e)
      (λ π, (trx π) ∘ (λ post '((a, _) -:: bl), tr π post (a -:: bl))).
  Proof.
    iIntros. iApply typed_body_tctx_incl; [done|].
    iApply type_let; [by eapply type_deref_shr_uniq_instr|apply tctx_incl_refl| |done].
    by move=>/= ??[[??]?].
  Qed.
End borrow.

Global Hint Resolve tctx_extract_hasty_borrow tctx_extract_hasty_reborrow | 10 : lrust_typing.
