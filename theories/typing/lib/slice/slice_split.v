From lrust.typing Require Export type.
From lrust.typing Require Import array_util typing.
From lrust.typing.lib Require Import slice.slice.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Open Scope nat.

Section slice_split.
  Context `{!typeG Σ}.

  Definition slice_split_at {𝔄} (ty: type 𝔄) : val :=
    fn: ["s"; "bi"] :=
      let: "l" := !"s" in let: "len" := !("s" +ₗ #1) in delete [ #2; "s"];;
      let: "i" := !"bi" in delete [ #1; "bi"];;
      let: "r" := new [ #4] in
      "r" <- "l";; "r" +ₗ #1 <- "i";;
      "r" +ₗ #2 <- "l" +ₗ "i" * #ty.(ty_size);; "r" +ₗ #3 <- "len" - "i";;
      return: ["r"].

  (* Rust's split_at *)
  Lemma slice_split_at_shr_type {𝔄} (ty: type 𝔄) :
    typed_val (slice_split_at ty)
      ((fn<α>(∅; shr_slice α ty, int) → shr_slice α ty * shr_slice α ty)
        (λ _ post '-[al; z], ∃i: nat, z = i ∧ i < length al ∧ post (take i al, drop i al))) tt.
  Proof.
    eapply type_fn; [apply _|]=>/= α ??[s[bi[]]]. simpl_subst.
    iIntros (?(v &?&[])?) "_ _ PROPH _ Na L C /=(s & bi & _) #Obs".
    rewrite !tctx_hasty_val. iDestruct "s" as ([|d]) "[#⧖ box]"=>//.
    case s as [[|s|]|]=>//=. iDestruct "bi" as ([|]) "[_ boxi]"=>//.
    case bi as [[|bi|]|]=>//=. rewrite split_mt_shr_slice.
    case d as [|]; [iDestruct "box" as "[>[] _]"|].
    iDestruct "box" as "[(%&%& %al & >->& >↦s & ↦s' & tys) †s]".
    wp_read. wp_let. wp_op. wp_read. wp_let. rewrite !freeable_sz_full.
    wp_apply (wp_delete [_;_] with "[↦s ↦s' $†s]"); [done|..].
    { rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton. iFrame. }
    iIntros "_". wp_seq. iDestruct "boxi" as "[(% & ↦bi & ->) †bi]".
    rewrite heap_mapsto_vec_singleton. wp_read. wp_let.
    rewrite -heap_mapsto_vec_singleton. wp_apply (wp_delete with "[$↦bi $†bi]"); [done|].
    iIntros "_". wp_seq. wp_apply wp_new; [done..|]. iIntros (?) "[†r ↦r]". wp_let.
    rewrite !heap_mapsto_vec_cons !shift_loc_assoc.
    iDestruct "↦r" as "(↦₀ & ↦₁ & ↦₂ & ↦₃ &_)".
    wp_write. wp_op. wp_write. do 3 wp_op. wp_write. do 2 wp_op. wp_write. do 2 wp_seq.
    iMod (proph_obs_sat with "PROPH Obs") as %(?& inat &->& Lt &_); [done|].
    rewrite length_vec_to_list in Lt. set ifin := nat_to_fin Lt.
    have Eqi: inat = ifin by rewrite fin_to_nat_to_fin. rewrite cctx_interp_singleton.
    iApply ("C" $! [# #_] -[(_, _)] with "Na L [-] []").
    - iSplitL; [|done]. rewrite tctx_hasty_val. iExists _. iFrame "⧖".
      rewrite -freeable_sz_full. iFrame "†r". iNext. iExists [_;_;_;_].
      rewrite !heap_mapsto_vec_cons heap_mapsto_vec_nil !shift_loc_assoc.
      rewrite -Nat2Z.inj_mul. rewrite -Nat2Z.inj_sub; [|lia]. iFrame "↦₀ ↦₁ ↦₂ ↦₃".
      iExists [_;_], [_;_]. iSplit; [done|]. rewrite (big_sepL_vtakedrop ifin).
      iDestruct "tys" as "[tys tys']". rewrite Eqi.
      iSplitL "tys"; iExists _,_,_; [by iFrame "tys"|]. iSplit; [done|].
      setoid_rewrite shift_loc_assoc_nat. setoid_rewrite <-Nat.mul_add_distr_r. iFrame.
    - iApply proph_obs_impl; [|done]=>/= ? [?[/Nat2Z.inj<-[_ +]]].
      rewrite Eqi. clear. move: ifin=> ifin ?. eapply eq_ind; [done|]. clear.
      induction al as [| ??? IHal ]; inv_fin ifin; [done|]=>/= ifin.
      by move: (IHal ifin)=> [=->->].
  Qed.

  (* Rust's split_at_mut *)
  Lemma slice_split_at_uniq_type {𝔄} (ty: type 𝔄) :
    typed_val (slice_split_at ty)
      ((fn<α>(∅; uniq_slice α ty, int) → uniq_slice α ty * uniq_slice α ty)
        ((λ π post '-[(al, ξ); z], ∃i: nat, z = i ∧ i < length al ∧
          ∀ ζ,
            (∀ k, i+k < length al →
              read_proph (𝔄 := 𝔄) (Proj ξ (i+k)) π = read_proph (Proj ζ k) π) →
          post ((take i al, ξ), (drop i al, ζ))))) tt.
  Proof.
    eapply type_fn; [apply _|]=>/= α ??[s[bi[]]]. simpl_subst.
    iIntros (tid ([v ξ] &?&[])?) "#LFT #TIME #PROPH #E Na L C /=(s & bi & _) #Obs".
    rewrite !tctx_hasty_val.
    iDestruct "s" as ([|d]) "[#⧖ box]"=>//. case s as [[|s|]|]=>//=.
    iDestruct "bi" as ([|d']) "[_ boxi]"=>//=. case bi as [[|bi|]|]=>//.
    rewrite split_mt_uniq_slice.
    iDestruct "box" as "[(#In & %l & %n & %d'' & %al & >[->%] & >↦s & ↦s' & uniqs) †s]".
    wp_read. wp_let. wp_op. wp_read. wp_let. rewrite !freeable_sz_full.
    wp_apply (wp_delete [_;_] with "[↦s ↦s' $†s]"); [done|..].
    { rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton. iFrame. }
    iIntros "_". wp_seq. iDestruct "boxi" as "[(% & ↦bi & ->) †bi]".
    rewrite heap_mapsto_vec_singleton. wp_read. wp_let.
    rewrite -heap_mapsto_vec_singleton. wp_apply (wp_delete with "[$↦bi $†bi]"); [done|].
    iIntros "_". wp_seq. wp_apply wp_new; [done..|]. iIntros (?) "[†r ↦r]". wp_let.
    rewrite !heap_mapsto_vec_cons !shift_loc_assoc.
    iDestruct "↦r" as "(↦₀ & ↦₁ & ↦₂ & ↦₃ &_)".
    wp_write. wp_op. wp_write. do 3 wp_op. wp_write. do 2 wp_op. wp_write. do 2 wp_seq.
    iMod (proph_obs_sat with "PROPH Obs") as %(?& inat &->& Lt &_); [done|].
    rewrite length_vec_to_list in Lt. set i := nat_to_fin Lt.
    have Eqi: inat = i by rewrite fin_to_nat_to_fin. clearbody i. subst inat.
    rewrite (big_sepL_vtakedrop i). iDestruct "uniqs" as "[uniqs uniqs']".
    iMod (lctx_lft_alive_tok α with "E L") as (?) "(α & L & ToL)"; [solve_typing..|].
    iMod (uniq_intro (𝔄:=vecₛ _ _) (vdrop i al) with "PROPH") as (ζ γ' Eqtyζ) "[Voζ Pcζ]"; [done|].
    iMod (uniq_split (n-i) with "PROPH Voζ Pcζ") as "[[%γl VoPcsζ] _]"; [done|].
    iDestruct (big_sepL_big_sepN with "uniqs'") as "uniqs'".
    iAssert (([∗ nat] j < n - i, uniq_body ty ((vdrop i al) !!! j) (Proj ζ j) _ α tid (l +ₗ[ty] (i + j)) ∗
                                 ⟨π, read_proph (𝔄:=𝔄) (Proj ξ (i + j)) π = read_proph (Proj ζ j) π⟩) ∗ _.[α])%I
      with "[> α uniqs' VoPcsζ]" as "[big α]".
    { iCombine "uniqs' VoPcsζ" as "big". rewrite -big_sepN_sep.
      iApply (big_sepN_fupd_frame with "[big] α"). iApply (big_sepN_impl with "big").
      iIntros "!> %j [(%γ'' & -> & Voξ & Bor) [Voζ Pcζ]] α".
      iMod (bor_acc_cons with "LFT Bor α") as "[(%&%& #? & Pcξ & ↦) ToBor]"; [done|].
      iMod (uniq_strip_later with "[$Voξ] Pcξ") as (<-<-) "[Voξ Pcξ]".
      iDestruct (uniq_proph_tok with "Voζ Pcζ") as "(Voζ & ζ & Pcζ)".
      iMod (uniq_preresolve _ _ [Proj ζ _] (read_proph (Proj ζ _)) with "PROPH Voξ Pcξ [$ζ //]")
        as "(#Obs' & [ζ _] & ToPc)"; [done|done|by apply proph_dep_read_proph|].
      iSpecialize ("Pcζ" with "ζ"). iMod ("ToBor" with "[ToPc] [↦ Pcζ]") as "[$$]".
      - revert ty. rewrite /compose /=. iIntros (ty) "!> (% & % & $ & Pcζ & $)".
        iMod (proph_ctrl_eqz with "PROPH Pcζ") as "Eqz"; [|apply nclose_subseteq|].
        { rewrite /= Eqtyζ /= decide_True //. apply fin_to_nat_lt. }
        iApply ("ToPc" with "Eqz").
      - iFrame "↦". iSplitR; [done|].
        rewrite /get_proj /compose /proj_syn_type decide_True_pi; [apply fin_to_nat_lt|].
        intros ?. rewrite nat_to_fin_to_nat //.
      - rewrite /= Eqtyζ /= /get_proj /compose /proj_syn_type decide_True_pi; [apply fin_to_nat_lt|].
        intros ?. rewrite nat_to_fin_to_nat //. by auto. }
    iDestruct (big_sepN_sep with "big") as "[uniqs' Obs']". iMod ("ToL" with "α L") as "L".
    rewrite cctx_interp_singleton. iApply ("C" $! [# #_] -[((_, _), (_, _))] with "Na L [-Obs'] [Obs']").
    - iSplitL; [|done]. rewrite tctx_hasty_val. iExists _. iFrame "⧖".
      rewrite -freeable_sz_full. iFrame "†r". iNext. iExists [_;_;_;_].
      rewrite !heap_mapsto_vec_cons heap_mapsto_vec_nil !shift_loc_assoc.
      rewrite -Nat2Z.inj_mul -Nat2Z.inj_sub; [|lia]. iFrame "↦₀ ↦₁ ↦₂ ↦₃".
      iExists [_;_], [_;_]. iSplit; [done|]. iFrame "uniqs In". iSplitR; [by auto|].
      iExists _,_,_,_; (iSplit; [done|]). rewrite big_sepL_big_sepN.
      iApply (big_sepN_impl with "uniqs'"). iIntros "!>" (j).
      rewrite shift_loc_assoc_nat -Nat.mul_add_distr_r /=. auto.
    - pose (i0:=0%nat).
      iAssert ⟨π, ∀ j: fin (n-i), read_proph (𝔄:=𝔄) (Proj ξ (i + Nat.tail_add i0 j)) π =
                                  read_proph (Proj ζ (Nat.tail_add i0 j)) π⟩%I with "[Obs']" as "Obs'".
      { rewrite (eq_refl: ([∗ nat] j < n-i, ⟨π, read_proph (Proj ξ (i + j)) π = read_proph (Proj ζ j) π⟩)%I
                        = ([∗ nat] j < n-i, ⟨π, read_proph (Proj ξ (i + Nat.tail_add i0 j)) π = read_proph (Proj ζ (Nat.tail_add i0 j)) π⟩)%I).
        iClear "Obs". clearbody i0. clear Eqtyζ al γl. iInduction (n-i) as [|j] "IH" forall (i0).
        - iApply proph_obs_true. intros π j'. inv_fin j'.
        - iDestruct "Obs'" as "[Obs Obs']". iDestruct ("IH" $! (S i0) with "Obs'") as "Obs'".
          iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [??] j'. by inv_fin j'. }
      iCombine "Obs Obs'" as "Obs''".
      subst i0. simpl. iApply (proph_obs_impl with "Obs''")=>π [[?[/Nat2Z.inj<-[_ +]]] Hξ].
      intro Imp. rewrite vec_to_list_take vec_to_list_drop. apply Imp. intros k Hk.
      rewrite length_vec_to_list in Hk. assert (Hk':k < n - i) by lia.
      specialize (Hξ (nat_to_fin Hk')). by rewrite fin_to_nat_to_fin in Hξ.
  Qed.
End slice_split.
