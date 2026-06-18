From lrust.typing Require Export type.
From lrust.typing Require Import array_util typing.
From lrust.typing.lib Require Import slice.slice.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅: syn_type).

Section array_slice.
  Context `{!typeG Σ}.

  Definition array_as_slice (n: nat) : val :=
    fn: ["ba"] :=
      let: "a" := !"ba" in delete [ #1; "ba"];;
      let: "r" := new [ #2] in
      "r" <- "a";; "r" +ₗ #1 <- #n;;
      return: ["r"].

  (* Rust's [T; n]::as_slice *)
  Lemma array_as_shr_slice_type {𝔄} n (ty: type 𝔄) :
    typed_val (array_as_slice n)
      ((fn<α>(∅; &shr{α} [ty;^ n]) → shr_slice α ty)
        (λ _ post '-[al], post al)) tt.
  Proof.
    eapply type_fn; [apply _|]=>/= α ??[ba[]]. simpl_subst.
    iIntros (?(? &[])?) "#LFT #TIME #PROPH E Na L C /=[ba _] #Obs".
    rewrite tctx_hasty_val. iDestruct "ba" as ([|d]) "[#⧖ box]"=>//.
    case ba as [[|ba|]|]=>//=. rewrite split_mt_ptr.
    case d as [|]; [by iDestruct "box" as "[>[] _]"|]=>/=.
    iDestruct "box" as "[(%& ↦ & tys) †]". wp_read. wp_let.
    rewrite freeable_sz_full -heap_mapsto_vec_singleton.
    wp_apply (wp_delete with "[$↦ $†]"); [done|]. iIntros "_". wp_seq.
    wp_apply wp_new; [done..|]. iIntros (?) "[† ↦]". wp_let.
    rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton.
    iDestruct "↦" as "[↦ ↦']". wp_write. wp_op. wp_write. do 2 wp_seq.
    rewrite cctx_interp_singleton.
    iApply ("C" $! [# #_] -[_] with "Na L [-] Obs"). iSplit; [|done].
    rewrite tctx_hasty_val. iExists (S _). rewrite/= split_mt_shr_slice.
    rewrite freeable_sz_full. iFrame "⧖ †". iNext. iExists _, _, _. by iFrame.
  Qed.

  (* Rust's [T; n]::as_mut_slice *)
  Lemma array_as_uniq_slice_type {𝔄} n (ty: type 𝔄) :
    typed_val (array_as_slice n)
      ((fn<α>(∅; &uniq{α} [ty;^ n]) → uniq_slice α ty)
        (λ π post '-[(al, ξ)],
           (∀ (k: fin n), @read_proph ξ (vecₛ 𝔄 n) π !!! k = read_proph (Proj ξ k) π) →
           post (vec_to_list al, ξ))) tt.
  Proof.
    eapply type_fn; [apply _|]=>/= α ??[ba[]]. simpl_subst.
    iIntros (?([al ξ]&[])?) "#LFT #TIME #PROPH E Na L C /=[ba _] Obs".
    rewrite tctx_hasty_val. iDestruct "ba" as ([|]) "[#⧖ box]"=>//.
    case ba as [[|ba|]|]=>//=. rewrite split_mt_uniq_bor.
    iDestruct "box" as "[(#In & %l &%&>%& >↦ba &%& >%Htyξ & >Vo & Bor) †ba]".
    wp_read. wp_let. rewrite freeable_sz_full -heap_mapsto_vec_singleton.
    wp_apply (wp_delete with "[$↦ba $†ba]"); [done|]. iIntros "_".
    iMod (lctx_lft_alive_tok α with "E L") as (?) "(α & L & ToL)"; [solve_typing..|].
    iMod (bor_acc_cons with "LFT Bor α") as "[big ToBor]"; [done|]. wp_seq.
    iDestruct "big" as (v' ?) "(_ & Pc & ↦tys)". rewrite split_mt_array.
    wp_apply wp_new; [done..|]. iIntros (?) "[†r ↦r]". wp_let.
    iDestruct (uniq_agree with "Vo Pc") as %[<-<-].
    rewrite !heap_mapsto_vec_cons. iDestruct "↦r" as "(↦r & ↦r' &_)".
    wp_write. wp_op. wp_write. do 2 wp_seq.
    iMod (uniq_split n with "PROPH Vo Pc") as "[[%γl VoPcs] ToPcξ]"; [done|].
    iDestruct (big_sepN_sep with "VoPcs") as "[Vos Pcs]".
    iMod ("ToBor" with "[ToPcξ] [↦tys Pcs]") as "[Bor α]"; last first.
    - iMod ("ToL" with "α L") as "L". rewrite cctx_interp_singleton.
      iMod (bor_big_sepL with "LFT Bor") as "Bors"; [done|].
      iApply ("C" $! [# #_] -[(vec_to_list al, ξ)] with "Na L [-Obs]").
      + rewrite/= right_id (tctx_hasty_val #_) -freeable_sz_full. iExists _.
        iFrame "⧖ †r". iNext. rewrite split_mt_uniq_slice. iFrame "In ∗".
        iExists _, _. iSplitR; [done|]. rewrite exists_big_sepL. iExists γl.
        rewrite !big_sepL_sep. iFrame. rewrite -big_sepL_sep big_sepL_big_sepN.
        iApply (big_sepN_impl with "Vos"). iIntros "!> %i".
        rewrite /= -Htyξ /= (decide_True_pi (fin_to_nat_lt i)) vlookup_zip_with nat_to_fin_to_nat.
        auto.
      + iApply (proph_obs_impl with "Obs")=>/= π Imp. apply Imp=>k.
        by rewrite read_proph_vlookup.
    - iNext. rewrite !big_sepL_big_sepN. iCombine "↦tys Pcs" as "↦tysPcs". rewrite -big_sepN_sep.
      iApply (big_sepN_impl with "↦tysPcs"). iIntros "!> %i [$ ?]".
      rewrite vlookup_zip_with /= (decide_True_pi (fin_to_nat_lt i)) nat_to_fin_to_nat. iFrame.
      iApply persistent_time_receipt_mono; [|done]. lia.
    - iIntros "!> big". rewrite exists_big_sepL. iDestruct "big" as (vl) "big". iExists vl.
      rewrite exists_big_sepL. iDestruct "big" as (dl) "big". iExists (list_max dl).
      rewrite !big_sepL_sep. iDestruct "big" as "(⧖s & Pcs & ↦tys)".
      iSplitL "⧖s"; [|iSplitL "Pcs ToPcξ"].
      + clear Htyξ. iInduction dl as [|] "IH"; inv_vec vl; inv_vec γl; inv_vec al; [|move => ?????? /=].
        { iApply persistent_time_receipt_mono; [|done]. simpl. lia. }
        iDestruct "⧖s" as "[⧖1 ⧖s]". iDestruct ("IH" with "⧖s") as ">⧖2". by iCombine "⧖1 ⧖2" as "$".
      + iApply "ToPcξ". rewrite big_sepL_big_sepN. repeat setoid_rewrite vlookup_zip_with. simpl.
        rewrite (_ : read_proph (𝔄 := vecₛ _ _) ξ = λ π, fun_to_vec (λ k, read_proph (Proj ξ k) π)); last first.
        { fun_ext=>π. apply vec_eq=>i. rewrite lookup_fun_to_vec read_proph_vlookup //. }
        simpl. pose (i0 := 0%nat). change (Proj ξ) with (Proj ξ ∘ Nat.tail_add i0).
        assert (Htyξi: ∀ i: fin n, pv_ty (Proj ξ (Nat.tail_add i0 i)) = 𝔄).
        { intros ?. rewrite /= -Htyξ /= decide_True //. apply fin_to_nat_lt. }
        clearbody i0. clear Htyξ al.
        iInduction dl as [|] "IH" forall (i0 Htyξi); inv_vec vl; inv_vec γl; [|move => ???? /=].
        { by iApply proph_obs_true. }
        iDestruct "Pcs" as "[Pc Pcs]".
        iMod (proph_ctrl_eqz with "PROPH Pc") as "Eqz"; [apply (Htyξi Fin.F1)|apply nclose_subseteq|].
        iMod ("IH" $! _ _ (S _) with "[] Pcs") as ">Obs"; iClear "IH".
        { iPureIntro=>?. apply (Htyξi (Fin.FS _)). }
        iCombine "Eqz Obs" as "Eqz". iApply (proph_obs_impl with "Eqz"). intros π [<- <-]. done.
      + iIntros "!>!>". rewrite split_mt_array !big_sepL_big_sepN.
        iApply (big_sepN_impl with "↦tys"). iIntros (i) "!> H".
        rewrite !vlookup_zip_with /=. iClear "#". iStopProof. do 3 f_equiv.
        apply ty_own_depth_mono. clear. induction i as [|n i IH]; inv_vec dl=>/=; [lia|].
        intros ? dl. specialize (IH dl). lia.
  Qed.
End array_slice.
