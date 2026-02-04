From lrust.typing Require Export type.
From lrust.typing Require Import uniq_array_util typing.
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
          ∀ (ξl: vec proph_var n),
           (∀ (k: fin n),
              @read_proph ξ (vecₛ 𝔄 n) π !!! k = read_proph (ξl !!! k) π) →
           length ξl = length al → post (zip al ξl))) tt.
  Proof.
    eapply type_fn; [apply _|]=>/= α ??[ba[]]. simpl_subst.
    iIntros (?([v ξ]&[])?) "#LFT #TIME #PROPH E Na L C /=[ba _] Obs".
    rewrite tctx_hasty_val. iDestruct "ba" as ([|]) "[#⧖ box]"=>//.
    case ba as [[|ba|]|]=>//=. rewrite split_mt_uniq_bor.
    iDestruct "box" as "[(#In & %ζ &%&>%& >↦ba &%&>%& >Vo & Bor) †ba]".
    wp_read. wp_let. rewrite freeable_sz_full -heap_mapsto_vec_singleton.
    wp_apply (wp_delete with "[$↦ba $†ba]"); [done|]. iIntros "_".
    iMod (lctx_lft_alive_tok α with "E L") as (?) "(α & L & ToL)"; [solve_typing..|].
    iMod (bor_acc_cons with "LFT Bor α") as "[big ToBor]"; [done|]. wp_seq.
    iDestruct "big" as (v' ?) "(_ & Pc & ↦tys)". rewrite split_mt_array.
    wp_apply wp_new; [done..|]. iIntros (?) "[†r ↦r]". wp_let.
    iDestruct (uniq_agree with "Vo Pc") as %[<-%const_inj <-].
    rewrite !heap_mapsto_vec_cons. iDestruct "↦r" as "(↦r & ↦r' &_)".
    wp_write. wp_op. wp_write. do 2 wp_seq.
    iMod (uniq_intro_vec' v with "PROPH") as (ζl γl ?) "VoPcs"; [done|].
    iDestruct (uniq_tok_vec with "VoPcs") as "[ζl VoPcs]".
    set aζl := vzip v ζl. set γaζl := vzip γl aζl.  set aπl' := vmap (λ ζ, read_proph (𝔄:=𝔄) ζ) ζl.
    iMod (uniq_preresolve (𝔄:=vecₛ _ _) γ ξ ζl (vapply aπl') with "PROPH Vo Pc ζl")
      as "(Obs' & ζl & ToPc)"; [done|done|apply proph_dep_prvars|].
    iCombine "Obs' Obs" as "#?". iSpecialize ("VoPcs" with "ζl").
    iDestruct (big_sepL_sep with "VoPcs") as "[Vos Pcs]".
    iMod ("ToBor" $! (big_sepL _ γaζl) with "[ToPc] [↦tys Pcs]") as "[Bor α]"; last first.
    - iMod ("ToL" with "α L") as "L". rewrite cctx_interp_singleton.
      iMod (bor_big_sepL with "LFT Bor") as "Bors"; [done|].
      iApply ("C" $! [# #_] -[vec_to_list aζl] with "Na L [-]").
      + rewrite/= right_id (tctx_hasty_val #_) -freeable_sz_full. iExists _.
        iFrame "⧖ †r". iNext. rewrite split_mt_uniq_slice. iFrame "In ∗".
        iExists _, _. iSplitR; [done|]. rewrite exists_big_sepL. iExists γl.
        rewrite !big_sepL_sep. iFrame. iPureIntro=>? [?[??]] /=. rewrite -vlookup_lookup'=>- []?.
        rewrite !vlookup_zip_with=>[=] ???. subst. auto.
      + iApply proph_obs_impl; [|done]=>/= π [Eq Imp].
        rewrite vec_to_list_zip_with. apply Imp; [|by rewrite !length_vec_to_list].
        intros. by rewrite Eq !vlookup_map.
    - iNext. iApply (merge_big_sepL_proph_ctrl_mt_ty_own with "[] Pcs ↦tys").
      iApply persistent_time_receipt_mono; [|done]. lia.
    - iIntros "!> big !>!>".
      iDestruct (split_big_sepL_proph_ctrl_mt_ty_own with "PROPH ⧖ big")
        as (wl ?) "($ & Eqzs & ↦tys)"=>//.
      setoid_rewrite split_mt_array. iFrame. iApply "ToPc". iApply (proph_eqz_prvars with "Eqzs").
  Qed.
End array_slice.
