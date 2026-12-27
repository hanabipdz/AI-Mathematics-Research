import Tree3F131Bound

/-! F(1,2,2)-free trees have a single vertex on the shorter arm
of every nonroot fork. The longer arm may have arbitrary length. -/
set_option maxHeartbeats 5000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3.RootedTree

theorem arm_below_of_mem (T : RootedTree) {w x a : Fin T.n}
    (hwx : Ancestor T w x) (ha : a ∈ T.arm w x) :
    Ancestor T w a ∧ w ≠ a := by
  have ha' := (T.mem_arm w x a).mp ha
  rcases T.common_ancestors_comparable hwx ha'.1 with h|h
  · exact ⟨h,fun he => ha'.2 (by rw [← he]; exact T.ancestor_refl _)⟩
  · exact False.elim (ha'.2 h)

theorem short_arm_of_noF122 (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 1 2 2).tree T)
    {w x y : Fin T.n} (hw : w ≠ T.root) (hl : IsLCA T w x y) :
    (T.arm w x).card ≤ 1 ∨ (T.arm w y).card ≤ 1 := by
  classical
  by_contra hn
  have hx : 1 < (T.arm w x).card := by omega
  have hy : 1 < (T.arm w y).card := by omega
  obtain ⟨a,ha,ha'⟩ := rankIn_surj (T.arm w x) 0 (by omega)
  obtain ⟨b,hb,hb'⟩ := rankIn_surj (T.arm w x) 1 hx
  obtain ⟨c,hc,hc'⟩ := rankIn_surj (T.arm w y) 0 (by omega)
  obtain ⟨d,hd,hd'⟩ := rankIn_surj (T.arm w y) 1 hy
  have h1 : a.val < b.val := rankIn_lt_val _ ha hb (by omega)
  have h2 : c.val < d.val := rankIn_lt_val _ hc hd (by omega)
  have ha0 := (T.mem_arm _ _ _).mp ha
  have hb0 := (T.mem_arm _ _ _).mp hb
  have hc0 := (T.mem_arm _ _ _).mp hc
  have hd0 := (T.mem_arm _ _ _).mp hd
  have hwa := (T.arm_below_of_mem hl.1 ha).1
  have hwc := (T.arm_below_of_mem hl.2.1 hc).1
  have hla := T.lca_shorten_left hl hwa ha0.1
  have hlc := T.lca_shorten_right hla hwc hc0.1
  have hab := (ancestor_iff_le_of_common ha0.1 hb0.1).mpr (by omega)
  have hcd := (ancestor_iff_le_of_common hc0.1 hd0.1).mpr (by omega)
  exact hf (T.F122_of_chains hw (T.arm_below_of_mem hl.1 ha).2
    (T.arm_below_of_mem hl.2.1 hc).2 hlc hab
    (fun he => by have := congrArg Fin.val he; omega) hcd
    (fun he => by have := congrArg Fin.val he; omega))

theorem thin_spoke_exists (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hg : ¬ Embeds (Shape.fork 1 2 2).tree T)
    {w : Fin T.n} (hw : T.Branch w) (hw0 : w ≠ T.root) :
    ∃ P : Spoke T T.n, P.w = w ∧ P.R.card = 1 := by
  classical
  obtain ⟨x,y,hx,hy,hxy,hl,hcov⟩ := T.III1_inner_cover hs hf hw0 hw
  have hsmall := T.short_arm_of_noF122 hg hw0 hl
  have hsize (C : Finset (Fin T.n)) : C.card ≤ T.n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ C
  have hpos {z : Fin T.n} (hz : Ancestor T w z) (hn : w ≠ z) :
      0 < (T.arm w z).card := by
    apply Finset.card_pos.mpr
    refine ⟨z,(T.mem_arm _ _ _).mpr ⟨T.ancestor_refl _,?_⟩⟩
    intro h; exact hn (T.ancestor_antisymm hz h)
  have hp := lca_proper_of_incomp hl (distinct_leaves_incomp hx hy hxy)
  by_cases h : (T.arm w y).card ≤ (T.arm w x).card
  · obtain ⟨P,hP,_,hR⟩ := Spoke.of_leaf_cover_exact T hw0 hx hy hxy hl
      (hsize _) (hsize _) hcov h
    refine ⟨P,hP,?_⟩
    rw [hR]
    have := hpos hl.2.1 hp.2
    rcases hsmall with hh|hh <;> omega
  · have hc' : ∀ u, Ancestor T w u → Ancestor T u y ∨ Ancestor T u x :=
      fun u hu => (hcov u hu).symm
    obtain ⟨P,hP,_,hR⟩ := Spoke.of_leaf_cover_exact T hw0 hy hx hxy.symm
      (lca_symm hl) (hsize _) (hsize _) hc' (by omega)
    refine ⟨P,hP,?_⟩
    rw [hR]
    have := hpos hl.1 hp.1
    rcases hsmall with hh|hh <;> omega

end WeakTree3.RootedTree
