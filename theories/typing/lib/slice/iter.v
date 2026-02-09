From lrust.typing Require Export type.
From lrust.typing Require Import typing array_util lib.option.
From lrust.typing.lib.slice Require Import slice.
Set Default Proof Using "Type".

Implicit Type (𝔄: syn_type).

Section iter.
  Context `{!typeG Σ}.

  (** For simplicity, we model the shared and unique iterators
    the same as the shared and unique slices *)

  (* Rust's Iter<'a, T> *)
  Definition iter_shr {𝔄} (κ: lft) (ty: type 𝔄) : type (listₛ 𝔄) :=
    shr_slice κ ty.

  (* Rust's IterMut<'a, T> *)
  Definition iter_uniq {𝔄} (κ: lft) (ty: type 𝔄) : type (listₛ 𝔄 * proph_varₛ) :=
    uniq_slice κ ty.

  Definition iter_next {𝔄} (ty: type 𝔄) : val :=
    fn: ["b"] :=
      let: "it" := !"b" in delete [ #1; "b"];;
      let: "len" := !("it" +ₗ #1) in
      if: "len" ≤ #0 then
        let: "r" := new [ #2] in "r" <-{Σ 0} ();; return: ["r"]
      else
        let: "l" := !"it" in
        "it" <- "l" +ₗ #ty.(ty_size);; "it" +ₗ #1 <- "len" - #1;;
        let: "r" := new [ #2] in "r" <-{Σ 1} "l";; return: ["r"].

  (* Rust's Iter::next *)
  Lemma iter_shr_next_type {𝔄} (ty: type 𝔄) :
    typed_val (iter_next ty)
      ((fn<(α, β)>(∅; &uniq{β} (iter_shr α ty)) → option_ty (&shr{α} ty))
        (λ π post '-[(al, ξ)],
          @read_proph ξ (listₛ 𝔄) π = tail al → post (hd_error al))) tt.
  Proof.
    eapply type_fn; [apply _|]. move=>/= [α β]??[b[]]. simpl_subst.
    iIntros (?[[v ξ][]]?) "#LFT TIME #PROPH #E Na L C /=[b _] #Obs".
    rewrite tctx_hasty_val. iDestruct "b" as ([|]) "[#⧖' box]"=>//.
    case b as [[|b|]|]=>//=. rewrite split_mt_uniq_bor.
    iDestruct "box" as "[(#In' & %it &%&>%& >↦b &%&>%& >Vo & Bor) †b]". wp_read.
    iMod (lctx_lft_alive_tok β with "E L") as (?) "(β & L & ToL)"; [solve_typing..|].
    iMod (bor_acc with "LFT Bor β") as "[big ToBor]"; [done|]. wp_let.
    iDestruct "big" as (? d') "(#⧖ & Pc & ↦it)". rewrite split_mt_shr_slice.
    case d' as [|]=>//=. iDestruct "↦it" as (? len al->) "(↦ & ↦' & tys)".
    rewrite freeable_sz_full -heap_mapsto_vec_singleton.
    wp_apply (wp_delete with "[$↦b $†b]"); [done|]. iIntros "_". wp_seq.
    iDestruct (uniq_agree with "Vo Pc") as %[Eq1 ->]. wp_op. wp_read. wp_let.
    wp_op. wp_case. case len as [|]=>/=.
    { iMod ("ToBor" with "[Pc ↦ ↦' tys]") as "[Bor β]".
      { iNext. iExists _, _. rewrite split_mt_shr_slice. iFrame "⧖". by iFrame. }
      iMod ("ToL" with "β L") as "L".
      iApply (type_type +[#it ◁ &uniq{β} (iter_shr α ty)] -[(v, ξ)]
        with "[] LFT TIME PROPH E Na L C [-] []").
      - iApply type_new; [done|]. intro_subst.
        iApply (type_sum_unit +[(); &shr{_} _]%T 0%fin);
          [done|solve_extract|solve_typing..|].
        iApply type_jump; [solve_typing|solve_extract|solve_typing].
      - rewrite/= !(tctx_hasty_val #_). iSplitL; [|done]. iExists _.
        iFrame "⧖' In'". iFrame. iPureIntro. split; [lia|done].
      - iApply proph_obs_eq; [|done]=> π. move: (equal_f Eq1 π)=>/= ->. by inv_vec al. }
    inv_vec al. move=> a al' /const_inj -> /=.
    wp_read. wp_let. wp_op. wp_write. do 2 wp_op. wp_write.
    have ->: S len - 1 = len by lia.
    iDestruct "tys" as "[ty tys]". rewrite shift_loc_0.
    iMod (uniq_update with "Vo Pc") as "[Vo Pc]".
    iMod ("ToBor" with "[Pc ↦ ↦' tys]") as "[Bor β]".
    { iNext. iExists _, _. rewrite split_mt_shr_slice. iFrame "⧖ Pc". iFrame.
      iExists _. iSplit; [done|]. by setoid_rewrite <-shift_loc_assoc_nat. }
    iMod ("ToL" with "β L") as "L".
    iApply (type_type +[#it ◁ &uniq{β} (iter_shr α ty); #l ◁ &shr{α} ty] -[(_, ξ); a]
      with "[] LFT TIME PROPH E Na L C [-] []").
    - iApply type_new; [done|]. intro_subst.
      iApply (type_sum_assign +[(); &shr{_} _]%T 1%fin);
        [done|solve_extract|solve_typing..|].
      iApply type_jump; [solve_typing|solve_extract|solve_typing].
    - rewrite/= !(tctx_hasty_val #_). iSplitL "Vo Bor"; [|iSplitL; [|done]].
      + iExists _. iFrame "⧖ In'". by iFrame.
      + iExists _. iFrame "⧖". iApply ty_shr_depth_mono; [|done]. lia.
    - done.
  Qed.

  (* Rust's IterMut::next *)
  Lemma iter_uniq_next_type {𝔄} (ty: type 𝔄) :
    typed_val (iter_next ty)
      ((fn<(α, β)>(∅; &uniq{β} (iter_uniq α ty)) → option_ty (&uniq{α} ty))
        (λ π post '-[((al, ζ), ξ)],
          match al with
          | [] => @read_proph ξ (listₛ 𝔄 * proph_varₛ) π = ([], ζ) → post None
          | a::al =>
            ∀ ω,
              (∀ k: fin (length al), @read_proph (Proj ω k) 𝔄 π = read_proph (Proj ζ (S k)) π) →
              @read_proph ξ (listₛ 𝔄 * proph_varₛ) π = (al, ω) →
              post (Some (a, Proj ζ 0))
          end)) tt.
  Proof.
    eapply type_fn; [apply _|]. move=>/= [α β]??[b[]]. simpl_subst.
    iIntros (?[[[? ζ] ξ][]]?) "#LFT TIME #PROPH #E Na L C /=[b _] #Obs".
    rewrite tctx_hasty_val. iDestruct "b" as ([|d]) "[#⧖' box]"=>//.
    case b as [[|b|]|]=>//=. rewrite split_mt_uniq_bor.
    iDestruct "box" as "[(#In' & %it &%&>%& >↦b &%&>%& >Vo & Bor) †b]". wp_read.
    iMod (lctx_lft_alive_tok β with "E L") as (?) "(β & L & ToL)"; [solve_typing..|].
    iMod (lctx_lft_alive_tok α with "E L") as (?) "(α & L & ToL')"; [solve_typing..|].
    iMod (bor_acc with "LFT Bor β") as "[big ToBor]"; [done|]. wp_let.
    iDestruct "big" as ([al' ?]?) "(#⧖ & Pc & ↦it)". rewrite split_mt_uniq_slice.
    iDestruct "↦it" as "(#In & %l & %len &%& big)".
    rewrite freeable_sz_full -heap_mapsto_vec_singleton.
    wp_apply (wp_delete with "[$↦b $†b]"); [done|]. iIntros "_". wp_seq.
    iDestruct "big" as (al [->?]) "(↦ & ↦' & uniqs)".
    iDestruct (uniq_agree with "Vo Pc") as %[[=-> <-]%const_inj <-].
    wp_op. wp_read. wp_let. wp_op. wp_case. destruct al as [|a len al].
    { iMod ("ToBor" with "[Pc ↦ ↦' uniqs]") as "[Bor β]".
      { iNext. iExists _, _. rewrite split_mt_uniq_slice. iFrame "⧖ Pc In". by iFrame. }
      iMod ("ToL'" with "α L") as "L".
      iMod ("ToL" with "β L") as "L".
      iApply (type_type +[#it ◁ &uniq{β} (iter_uniq α ty)] -[(([], ζ), ξ)]
        with "[] LFT TIME PROPH E Na L C [-] []").
      - iApply type_new; [done|]. intro_subst.
        iApply (type_sum_unit +[(); &uniq{_} _]%T 0%fin);
          [done|solve_extract|solve_typing..|].
        iApply type_jump; [solve_typing|solve_extract|solve_typing].
      - rewrite/= !(tctx_hasty_val #_). iSplitL; [|done]. iExists _.
        iFrame "⧖' In'". iFrame. iPureIntro. split; [lia|done].
      - iApply proph_obs_eq; [|done]=> π. done. }
    simpl. wp_read. wp_let. wp_op. wp_write. do 2 wp_op. wp_write.
    iDestruct "uniqs" as "[uniq uniqs]". rewrite shift_loc_0.
    iMod (uniq_intro (𝔄:=vecₛ _ _) (const al) with "PROPH") as (ω γ' Eqtyω) "[Voω Pcω]"; [done|].
    iMod (uniq_split len with "PROPH Voω Pcω") as "[[%γl VoPcsω] _]"; [done|].
    iDestruct (big_sepL_big_sepN with "uniqs") as "uniqs".
    iAssert (([∗ nat] i < len, uniq_body ty (al !!! i) (Proj ω i) _ α tid (l +ₗ[ty] S i) ∗
                                ⟨π, read_proph (𝔄:=𝔄) (Proj ζ (S i)) π = read_proph (Proj ω i) π⟩) ∗ _.[α])%I
      with "[> α uniqs VoPcsω]" as "[big α]".
    { iCombine "uniqs VoPcsω" as "big". rewrite -big_sepN_sep.
      iApply (big_sepN_fupd_frame with "[big] α"). iApply (big_sepN_impl with "big").
      iIntros "!> %i [(%γ'' & -> & Voζ & Bor) [Voω Pcω]] α".
      iMod (bor_acc_cons with "LFT Bor α") as "[(%&%& #? & Pcζ & ↦) ToBor]"; [done|].
      iMod (uniq_strip_later with "[$Voζ] Pcζ") as (<-%const_inj <-) "[Voζ Pcζ]".
      iDestruct (uniq_proph_tok with "Voω Pcω") as "(Voω & ω & Pcω)".
      iMod (uniq_preresolve _ _ [Proj ω _] (read_proph (Proj ω _)) with "PROPH Voζ Pcζ [$ω //]")
        as "(#Obs' & [ω _] & ToPc)"; [done|done|by apply proph_dep_read_proph|].
      iSpecialize ("Pcω" with "ω"). iMod ("ToBor" with "[ToPc] [↦ Pcω]") as "[$$]".
      - revert ty. rewrite /compose /=. iIntros (ty) "!> (% & % & $ & Pcω & $) !>!>".
        iDestruct (proph_ctrl_eqz with "PROPH Pcω") as "Eqz".
        { rewrite /= Eqtyω /= decide_True //. apply fin_to_nat_lt. }
        iApply ("ToPc" with "Eqz").
      - iFrame "↦". iSplitR; [done|].
        rewrite /get_proj /compose /proj_syn_type decide_True_pi; [apply fin_to_nat_lt|].
        intros ?. rewrite nat_to_fin_to_nat //.
      - rewrite /= Eqtyω /= /get_proj /compose /proj_syn_type decide_True_pi; [apply fin_to_nat_lt|].
        intros ?. rewrite nat_to_fin_to_nat //. by auto. }
    iDestruct (big_sepN_sep with "big") as "[uniqs Obs']".
    iMod (uniq_update with "Vo Pc") as "[Vo Pc]".
    iMod ("ToBor" with "[Pc ↦ ↦' uniqs]") as "[Bor β]".
    { replace (S len - 1) with (Z.of_nat len) by lia. setoid_rewrite split_mt_uniq_slice.
      iExists (_, _). iFrame "Pc ↦ ↦' In ⧖".  iExists _, _. iSplitR; [done|].
      rewrite big_sepL_big_sepN /=. setoid_rewrite <-shift_loc_assoc_nat. done. }
    iMod ("ToL'" with "α L") as "L". iMod ("ToL" with "β L") as "L".
    iApply (type_type +[#it ◁ &uniq{β} (iter_uniq α ty); #l ◁ &uniq{α} ty]
      -[(_, ξ); (a, Proj ζ 0)] with "[] LFT TIME PROPH E Na L C [-Obs'] [Obs']").
    - iApply type_new; [done|]. intro_subst.
      iApply (type_sum_assign +[(); &uniq{_} _]%T 1%fin);
        [done|solve_extract|solve_typing..|].
      iApply type_jump; [solve_typing|solve_extract|solve_typing].
    - rewrite/= !(tctx_hasty_val #_). iSplitL "Vo Bor"; [|iSplitL; [|done]].
      + iExists _. iFrame "⧖ In'". by iFrame.
      + iExists _. iFrame "⧖ In uniq". auto with lia.
    - pose (i0:=0%nat).
      iAssert ⟨π, ∀ i: fin len, read_proph (𝔄:=𝔄) (Proj ζ (S (Nat.tail_add i0 i))) π =
                                read_proph (Proj ω (Nat.tail_add i0 i)) π⟩%I with "[Obs']" as "Obs'".
      { rewrite (eq_refl: ([∗ nat] i < len, ⟨π, read_proph (Proj ζ (S i)) π = read_proph (Proj ω i) π⟩)%I
                        = ([∗ nat] i < len, ⟨π, read_proph (Proj ζ (S (Nat.tail_add i0 i))) π = read_proph (Proj ω (Nat.tail_add i0 i)) π⟩)%I).
        iClear "Obs". clearbody i0. clear Eqtyω al γl. iInduction len as [|len] "IH" forall (i0).
        - iApply proph_obs_true. intros π i. inv_fin i.
        - iDestruct "Obs'" as "[Obs Obs']". iDestruct ("IH" $! (S i0) with "Obs'") as "Obs'".
          iCombine "Obs Obs'" as "Obs". iApply (proph_obs_impl with "Obs")=> π [??] i. by inv_fin i. }
      iCombine "Obs Obs'" as "Obs'". iApply (proph_obs_impl with "Obs'")=>/= π [Imp Hrp]. apply Imp.
      rewrite length_vec_to_list. auto.
  Qed.

  Definition iter_next_back {𝔄} (ty: type 𝔄) : val :=
    fn: ["b"] :=
      let: "it" := !"b" in delete [ #1; "b"];;
      let: "len" := !("it" +ₗ #1) in
      if: "len" ≤ #0 then
        let: "r" := new [ #2] in "r" <-{Σ 0} ();; return: ["r"]
      else
        let: "len'" := "len" - #1 in "it" +ₗ #1 <- "len'";;
        let: "l'" := !"it" +ₗ "len'" * #ty.(ty_size) in
        let: "r" := new [ #2] in "r" <-{Σ 1} "l'";; return: ["r"].

  (* Rust's Iter::next_back *)
  Lemma iter_shr_next_back_type {𝔄} (ty: type 𝔄) :
    typed_val (iter_next_back ty)
      ((fn<(α, β)>(∅; &uniq{β} (iter_shr α ty)) → option_ty (&shr{α} ty))
        (λ π post '-[(al, ξ)], @read_proph ξ (listₛ _) π = removelast al → post (last_error al))) tt.
  Proof.
    eapply type_fn; [apply _|]. move=>/= [α β]??[b[]]. simpl_subst.
    iIntros (?[[v ξ][]]?) "#LFT TIME #PROPH #E Na L C /=[b _] #Obs".
    rewrite tctx_hasty_val. iDestruct "b" as ([|]) "[#⧖' box]"=>//.
    case b as [[|b|]|]=>//=. rewrite split_mt_uniq_bor.
    iDestruct "box" as "[(#In' & %it &%&>%& >↦b &%&>%& >Vo & Bor) †b]". wp_read.
    iMod (lctx_lft_alive_tok β with "E L") as (?) "(β & L & ToL)"; [solve_typing..|].
    iMod (bor_acc with "LFT Bor β") as "[big ToBor]"; [done|]. wp_let.
    iDestruct "big" as (? d') "(#⧖ & Pc & ↦it)". rewrite split_mt_shr_slice.
    case d' as [|]=>//=. iDestruct "↦it" as (? len al->) "(↦ & ↦' & tys)".
    rewrite freeable_sz_full -heap_mapsto_vec_singleton.
    wp_apply (wp_delete with "[$↦b $†b]"); [done|]. iIntros "_". wp_seq.
    iDestruct (uniq_agree with "Vo Pc") as %[->%const_inj ->]. wp_op. wp_read. wp_let.
    wp_op. wp_case. case len as [|]=>/=.
    { iMod ("ToBor" with "[Pc ↦ ↦' tys]") as "[Bor β]".
      { iNext. iExists _, _. rewrite split_mt_shr_slice. iFrame "⧖ Pc". by iFrame. }
      iMod ("ToL" with "β L") as "L".
      iApply (type_type +[#it ◁ &uniq{β} (iter_shr α ty)] -[(_, ξ)]
        with "[] LFT TIME PROPH E Na L C [-] []").
      - iApply type_new; [done|]. intro_subst.
        iApply (type_sum_unit +[(); &shr{_} _]%T 0%fin);
          [done|solve_extract|solve_typing..|].
        iApply type_jump; [solve_typing|solve_extract|solve_typing].
      - rewrite/= !(tctx_hasty_val #_). iSplitL; [|done]. iExists _.
        iFrame "⧖' In'". iFrame. iPureIntro. split; [lia|done].
      - iApply proph_obs_eq; [|done]=> ?. by inv_vec al. }
    iDestruct (big_sepL_vinitlast with "tys") as "[tys ty]".
    set al' := vinit _. set a := vlast _.
    wp_op. wp_let. wp_op. wp_write. wp_read. do 2 wp_op. wp_let.
    have ->: S len - 1 = len by lia. rewrite -Nat2Z.inj_mul.
    iMod (uniq_update with "Vo Pc") as "[Vo Pc]".
    iMod ("ToBor" with "[Pc ↦ ↦' tys]") as "[Bor β]".
    { iNext. iExists _, _. rewrite split_mt_shr_slice. iFrame "⧖ Pc". by iFrame. }
    iMod ("ToL" with "β L") as "L".
    iApply (type_type +[#it ◁ &uniq{β} (iter_shr α ty); #(l +ₗ[ty] len) ◁ &shr{α} ty] -[(_, ξ); a]
      with "[] LFT TIME PROPH E Na L C [-] []").
    - iApply type_new; [done|]. intro_subst.
      iApply (type_sum_assign +[(); &shr{_} _]%T 1%fin);
        [done|solve_extract|solve_typing..|].
      iApply type_jump; [solve_typing|solve_extract|solve_typing].
    - rewrite/= !(tctx_hasty_val #_). iSplitL "Vo Bor"; [|iSplitL; [|done]].
      + iExists _. iFrame "⧖ In'". by iFrame.
      + iExists _. iFrame "⧖". iApply ty_shr_depth_mono; [|done]. lia.
    - iApply proph_obs_impl; [|done] => /= ?. clear.
      have ->: last_error al = Some (a).
      { inv_vec al=>/= + al'. by elim al'; [done|] =>/= *. }
      have ->: removelast al = al'.
      { inv_vec al=>/= + al'. elim al'; [done|]=>/= *. by f_equal. }
      done.
  Qed.

  (* Rust's IterMut::next_back *)
  Lemma iter_uniq_next_back_type {𝔄} (ty: type 𝔄) :
    typed_val (iter_next_back ty)
      ((fn<(α, β)>(∅; &uniq{β} (iter_uniq α ty)) → option_ty (&uniq{α} ty))
        (λ π post '-[((al, ζ), ξ)],
          match last_error al with
          | None => @read_proph ξ (listₛ 𝔄 * proph_varₛ) π = ([], ζ) → post None
          | Some(a) =>
              @read_proph ξ (listₛ 𝔄 * proph_varₛ) π = (removelast al, ζ) →
              post (Some (a, Proj ζ (length al - 1)))
          end)) tt.
  Proof.
    eapply type_fn; [apply _|]. move=>/= [α β]??[b[]]. simpl_subst.
    iIntros (?[[[v ζ] ξ][]]?) "#LFT TIME #PROPH #E Na L C /=[b _] #Obs".
    rewrite tctx_hasty_val. iDestruct "b" as ([|]) "[#⧖' box]"=>//.
    case b as [[|b|]|]=>//=. rewrite split_mt_uniq_bor.
    iDestruct "box" as "[(#In' & %it &%&>%& >↦b &%&>%& >Vo & Bor) †b]". wp_read.
    iMod (lctx_lft_alive_tok β with "E L") as (?) "(β & L & ToL)"; [solve_typing..|].
    iMod (bor_acc with "LFT Bor β") as "[big ToBor]"; [done|]. wp_let.
    iDestruct "big" as ([l' ?]?) "(#⧖ & Pc & ↦it)". rewrite split_mt_uniq_slice.
    iDestruct "↦it" as "(#In & %l & %len &%& big)".
    rewrite freeable_sz_full -heap_mapsto_vec_singleton.
    wp_apply (wp_delete with "[$↦b $†b]"); [done|]. iIntros "_". wp_seq.
    iDestruct "big" as (al [->?]) "(↦ & ↦' & uniqs)".
    iDestruct (uniq_agree with "Vo Pc") as %[[=-> <-]%const_inj <-].
    wp_op. wp_read. wp_let. wp_op. wp_case. case len as [|]=>/=.
    { iMod ("ToBor" with "[Pc ↦ ↦' uniqs]") as "[Bor β]".
      { iNext. iExists _, _. rewrite split_mt_uniq_slice. iFrame "⧖ Pc In". by iFrame. }
      iMod ("ToL" with "β L") as "L".
      iApply (type_type +[#it ◁ &uniq{β} (iter_uniq α ty)] -[(_, ξ)]
        with "[] LFT TIME PROPH E Na L C [-] []").
      - iApply type_new; [done|]. intro_subst.
        iApply (type_sum_unit +[(); &uniq{_} _]%T 0%fin);
          [done|solve_extract|solve_typing..|].
        iApply type_jump; [solve_typing|solve_extract|solve_typing].
      - rewrite/= !(tctx_hasty_val #_). iSplitL; [|done]. iExists _.
        iFrame "⧖' In'". iFrame. iPureIntro. split; [lia|done].
      - iApply proph_obs_impl; [|done]=> ?. by inv_vec al. }
    iDestruct (big_sepL_vinitlast with "uniqs") as "[uniqs uniq]".
    set al' := vinit _. set a := vlast _.
    wp_op. wp_let. wp_op. wp_write. wp_read. do 2 wp_op. wp_let.
    have ->: S len - 1 = len by lia. rewrite -Nat2Z.inj_mul.
    iMod (uniq_update with "Vo Pc") as "[Vo Pc]".
    iMod ("ToBor" with "[Pc ↦ ↦' uniqs]") as "[Bor β]".
    { iNext. iExists (_, _), _. rewrite split_mt_uniq_slice. iFrame "⧖ Pc In". by iFrame. }
    iMod ("ToL" with "β L") as "L". rewrite /uniq_body.
    iApply (type_type +[#it ◁ &uniq{β} (iter_uniq α ty); #(l +ₗ[ty] len) ◁ &uniq{α} ty]
      -[(_, _); (a, Proj ζ len)]
      with "[] LFT TIME PROPH E Na L C [-] []").
    - iApply type_new; [done|]. intro_subst.
      iApply (type_sum_assign +[(); &uniq{_} _]%T 1%fin); [done|solve_extract|solve_typing..|].
      iApply type_jump; [solve_typing|solve_extract|solve_typing].
    - rewrite/= !(tctx_hasty_val #_). iSplitL "Vo Bor"; [|iSplitL; [|done]].
      + iExists _. iFrame "⧖ In'". by iFrame.
      + iExists _. iFrame "⧖ In". iFrame. iPureIntro. lia.
    - iApply proph_obs_impl; [|done]=>/= ?. clear.
      rewrite -vec_to_list_last_error length_vec_to_list. have ->: (S len - 1)%nat = len by lia.
      intros Imp Hξ. apply Imp. by rewrite Hξ vec_to_list_init.
  Qed.
End iter.
