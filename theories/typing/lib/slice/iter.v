From lrust.typing Require Export type.
From lrust.typing Require Import typing uniq_array_util lib.option.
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
  Definition iter_uniq {𝔄} (κ: lft) (ty: type 𝔄) : type (listₛ (𝔄 * proph_varₛ)) :=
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
        (λ π post '-[(al, i)],
          @read_proph i (listₛ 𝔄) π = tail al → post (hd_error al))) tt.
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
        (λ π post '-[(aal, i)],
           @read_proph i (listₛ (𝔄 * proph_varₛ)) π = tail aal → post (hd_error aal))) tt.
  Proof.
    eapply type_fn; [apply _|]. move=>/= [α β]??[b[]]. simpl_subst.
    iIntros (?[[v ξ][]]?) "#LFT TIME #PROPH #E Na L C /=[b _] #Obs".
    rewrite tctx_hasty_val. iDestruct "b" as ([|]) "[#⧖' box]"=>//.
    case b as [[|b|]|]=>//=. rewrite split_mt_uniq_bor.
    iDestruct "box" as "[(#In' & %it &%&>%& >↦b &%&>%& >Vo & Bor) †b]". wp_read.
    iMod (lctx_lft_alive_tok β with "E L") as (?) "(β & L & ToL)"; [solve_typing..|].
    iMod (bor_acc with "LFT Bor β") as "[big ToBor]"; [done|]. wp_let.
    iDestruct "big" as (??) "(#⧖ & Pc & ↦it)". rewrite split_mt_uniq_slice.
    iDestruct "↦it" as "(#In & %l & %len &%& big)".
    rewrite freeable_sz_full -heap_mapsto_vec_singleton.
    wp_apply (wp_delete with "[$↦b $†b]"); [done|]. iIntros "_". wp_seq.
    iDestruct "big" as (aζl [->?]) "(↦ & ↦' & uniqs)".
    iDestruct (uniq_agree with "Vo Pc") as %[Eq1 <-].
    wp_op. wp_read. wp_let. wp_op. wp_case. case len as [|].
    { iMod ("ToBor" with "[Pc ↦ ↦' uniqs]") as "[Bor β]".
      { iNext. iExists _, _. rewrite split_mt_uniq_slice. iFrame "⧖ Pc In". by iFrame. }
      iMod ("ToL" with "β L") as "L".
      iApply (type_type +[#it ◁ &uniq{β} (iter_uniq α ty)] -[(v, ξ)]
        with "[] LFT TIME PROPH E Na L C [-] []").
      - iApply type_new; [done|]. intro_subst.
        iApply (type_sum_unit +[(); &uniq{_} _]%T 0%fin);
          [done|solve_extract|solve_typing..|].
        iApply type_jump; [solve_typing|solve_extract|solve_typing].
      - rewrite/= !(tctx_hasty_val #_). iSplitL; [|done]. iExists _.
        iFrame "⧖' In'". iFrame. iPureIntro. split; [lia|done].
      - iApply proph_obs_eq; [|done]=> π. move: (equal_f Eq1 π)=>/= ->. by inv_vec aζl. }
    inv_vec aζl. move=> [a ζ] aζl /const_inj -> /=.
    wp_read. wp_let. wp_op. wp_write. do 2 wp_op. wp_write.
    have ->: S len - 1 = len by lia.
    iDestruct "uniqs" as "[uniq uniqs]". rewrite shift_loc_0.
    iMod (uniq_update with "Vo Pc") as "[Vo Pc]".
    iMod ("ToBor" with "[Pc ↦ ↦' uniqs]") as "[Bor β]".
    { iNext. iExists _, _. rewrite split_mt_uniq_slice. iFrame "⧖ Pc In".
      iExists _, _, _, aζl. setoid_rewrite <-shift_loc_assoc_nat. by iFrame. }
    iMod ("ToL" with "β L") as "L". rewrite /uniq_body.
    iApply (type_type +[#it ◁ &uniq{β} (iter_uniq α ty); #l ◁ &uniq{α} ty]
      -[(_, ξ); (a, ζ)] with "[] LFT TIME PROPH E Na L C [-] []").
    - iApply type_new; [done|]. intro_subst.
      iApply (type_sum_assign +[(); &uniq{_} _]%T 1%fin);
        [done|solve_extract|solve_typing..|].
      iApply type_jump; [solve_typing|solve_extract|solve_typing].
    - rewrite/= !(tctx_hasty_val #_). iSplitL "Vo Bor"; [|iSplitL; [|done]].
      + iExists _. iFrame "⧖ In'". by iFrame.
      + iExists _. iFrame "⧖ In". iFrame. iPureIntro. lia.
    - done.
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
        (λ π post '-[(al, i)], @read_proph i (listₛ _) π = removelast al → post (last_error al))) tt.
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
        (λ π post '-[(aal, i)],
          @read_proph i (listₛ (𝔄 * proph_varₛ)) π = removelast aal → post (last_error aal))) tt.
  Proof.
    eapply type_fn; [apply _|]. move=>/= [α β]??[b[]]. simpl_subst.
    iIntros (?[[v ξ][]]?) "#LFT TIME #PROPH #E Na L C /=[b _] #Obs".
    rewrite tctx_hasty_val. iDestruct "b" as ([|]) "[#⧖' box]"=>//.
    case b as [[|b|]|]=>//=. rewrite split_mt_uniq_bor.
    iDestruct "box" as "[(#In' & %it &%&>%& >↦b &%&>%& >Vo & Bor) †b]". wp_read.
    iMod (lctx_lft_alive_tok β with "E L") as (?) "(β & L & ToL)"; [solve_typing..|].
    iMod (bor_acc with "LFT Bor β") as "[big ToBor]"; [done|]. wp_let.
    iDestruct "big" as (??) "(#⧖ & Pc & ↦it)". rewrite split_mt_uniq_slice.
    iDestruct "↦it" as "(#In & %l & %len &%& big)".
    rewrite freeable_sz_full -heap_mapsto_vec_singleton.
    wp_apply (wp_delete with "[$↦b $†b]"); [done|]. iIntros "_". wp_seq.
    iDestruct "big" as (aζl [->?]) "(↦ & ↦' & uniqs)".
    iDestruct (uniq_agree with "Vo Pc") as %[Eq1 <-].
    rewrite const_inj in Eq1. subst.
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
      - iApply proph_obs_impl; [|done]=> ?. by inv_vec aζl. }
    iDestruct (big_sepL_vinitlast with "uniqs") as "[uniqs uniq]".
    set aζl' := vinit _. set aζ := vlast _.
    wp_op. wp_let. wp_op. wp_write. wp_read. do 2 wp_op. wp_let.
    have ->: S len - 1 = len by lia. rewrite -Nat2Z.inj_mul.
    iMod (uniq_update with "Vo Pc") as "[Vo Pc]".
    iMod ("ToBor" with "[Pc ↦ ↦' uniqs]") as "[Bor β]".
    { iNext. iExists _, _. rewrite split_mt_uniq_slice. iFrame "⧖ Pc In". by iFrame. }
    iMod ("ToL" with "β L") as "L". rewrite /uniq_body.
    iApply (type_type +[#it ◁ &uniq{β} (iter_uniq α ty); #(l +ₗ[ty] len) ◁ &uniq{α} ty]
      -[(_, _); (aζ.1, aζ.2)]
      with "[] LFT TIME PROPH E Na L C [-] []").
    - iApply type_new; [done|]. intro_subst.
      iApply (type_sum_assign +[(); &uniq{_} _]%T 1%fin);
        [done|solve_extract|solve_typing..|].
      iApply type_jump; [solve_typing|solve_extract|solve_typing].
    - rewrite/= !(tctx_hasty_val #_). iSplitL "Vo Bor"; [|iSplitL; [|done]].
      + iExists _. iFrame "⧖ In'". by iFrame.
      + iExists _. iFrame "⧖ In". iFrame. iPureIntro. lia.
    - iApply proph_obs_impl; [|done]=>/= ?. clear.
      have ->: last_error aζl = Some (aζ.1, aζ.2).
      { inv_vec aζl=>/= + aζl'. by elim aζl'; [intros []; done|]=>/= *. }
      have ->: removelast aζl = aζl'.
      { inv_vec aζl=>/= + aζl'. elim aζl'; [done|]=>/= *. by f_equal. }
      done.
  Qed.
End iter.
