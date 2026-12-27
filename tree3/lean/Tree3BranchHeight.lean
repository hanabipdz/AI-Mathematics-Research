import Tree3ShallowDeep

/-! A branch with a four-edge descending chain contains F(0,4,1).
The root of an embedding may be placed at the branch vertex. -/
namespace WeakTree3.RootedTree

theorem branch_opposite (T : RootedTree) {w u : Fin T.n}
    (hw : T.Branch w) (hu : Ancestor T w u) :
    ∃ v, w ≠ v ∧ IsLCA T w u v := by
  obtain ⟨x,y,hx,hy,hxy⟩ := hw
  obtain ⟨a,ha⟩ := T.lca_exists u x
  obtain ⟨b,hb⟩ := T.lca_exists u y
  have hwa := ha.2.2 w hu hxy.1
  have hwb := hb.2.2 w hu hxy.2.1
  by_cases he : a = w
  · exact ⟨x,hx,by simpa only [he] using ha⟩
  by_cases he' : b = w
  · exact ⟨y,hy,by simpa only [he'] using hb⟩
  rcases T.common_ancestors_comparable ha.1 hb.1 with hab|hba
  · have haw := hxy.2.2 a ha.2.1 (T.ancestor_trans hab hb.2.1)
    exact False.elim (he (T.ancestor_antisymm haw hwa))
  · have hbw := hxy.2.2 b (T.ancestor_trans hba ha.2.1) hb.2.1
    exact False.elim (he' (T.ancestor_antisymm hbw hwb))

theorem F041_of_chain (T : RootedTree) {w a b c d : Fin T.n}
    (hw : T.Branch w) (hwa : Ancestor T w a) (nwa : w ≠ a)
    (hab : Ancestor T a b) (nab : a ≠ b)
    (hbc : Ancestor T b c) (nbc : b ≠ c)
    (hcd : Ancestor T c d) (ncd : c ≠ d) :
    Embeds (Shape.fork 0 4 1).tree T := by
  obtain ⟨z,nwz,haz⟩ := T.branch_opposite hw hwa
  have hbz := lca_extend_left haz nwa hab
  have hac := T.ancestor_trans hab hbc
  have hcz := lca_extend_left haz nwa hac
  have had := T.ancestor_trans hac hcd
  have hdz := lca_extend_left haz nwa had
  have hwb := T.ancestor_trans hwa hab
  have hwc := T.ancestor_trans hwa hac
  have hwd := T.ancestor_trans hwa had
  have hbd := T.ancestor_trans hbc hcd
  have h1 := strict_ancestor_val T hwa nwa
  have h2 := strict_ancestor_val T hab nab
  have h3 := strict_ancestor_val T hbc nbc
  have h4 := strict_ancestor_val T hcd ncd
  have naz := incomp_ne (proper_lca_incomp haz nwa nwz)
  have nbz := incomp_ne (proper_lca_incomp hbz
    (by intro he; have := congrArg Fin.val he; omega) nwz)
  have ncz := incomp_ne (proper_lca_incomp hcz
    (by intro he; have := congrArg Fin.val he; omega) nwz)
  have ndz := incomp_ne (proper_lca_incomp hdz
    (by intro he; have := congrArg Fin.val he; omega) nwz)
  let f : Fin (Shape.fork 0 4 1).size → Fin T.n := (fun i => (if i.val = 0 then w else (if i.val = 1 then a else (if i.val = 2 then b else (if i.val = 3 then c else (if i.val = 4 then d else z))))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp_all [f,ne_comm] <;> omega
  · intro i j hij
    have hh := (Shape.ancestor_iff (Shape.fork 0 4 1) i j).mp hij
    have hwz := haz.2.1
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp_all [f,T.ancestor_refl,hwa,hab,hbc,hcd,hac,had,hwb,hwc,hwd,hwz,hbd]
  · intro p i j hl hn
    rcases Shape.fork_lca_cases p i j hl with ⟨hz,hh⟩|⟨hz,hh⟩|⟨hz,hi,hj⟩
    · exact False.elim (hn.1 ((Shape.ancestor_iff _ _ _).mpr hh))
    · exact False.elim (hn.2 ((Shape.ancestor_iff _ _ _).mpr hh))
    · fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [Shape.rel] at hz hi hj <;>
        simp_all [f,haz,hbz,hcz,hdz,lca_symm haz,lca_symm hbz,lca_symm hcz,lca_symm hdz]

-- If a tree has a branch, avoids F(2,1,1) and F(0,4,1), its
-- height is at most four. If the root is a branch, height is at most three.
theorem parent_three_of_root_branch (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 4 1).tree T) (hb : T.Branch T.root)
    (v : Fin T.n) : T.parent (T.parent (T.parent v)) = T.root := by
  let c := T.parent v
  let b := T.parent c
  let a := T.parent b
  change a = T.root
  by_contra hn
  have ha : a.val ≠ 0 := fun he => hn (Fin.ext he)
  have h₁ := T.parent_le b
  have h₂ := T.parent_le c
  have h₃ := T.parent_le v
  have hb' : b.val ≠ 0 := by change a.val ≤ b.val at h₁; omega
  have hc : c.val ≠ 0 := by change b.val ≤ c.val at h₂; omega
  have hv : v.val ≠ 0 := by change c.val ≤ v.val at h₃; omega
  have hab : a.val < b.val := T.decreases b hb'
  have hbc : b.val < c.val := T.decreases c hc
  have hcv : c.val < v.val := T.decreases v hv
  exact hf (T.F041_of_chain hb (T.root_ancestor a)
    (by intro he; have := congrArg Fin.val he; change 0 = a.val at this; omega)
    (T.parent_ancestor b) (by intro he; have := congrArg Fin.val he; omega)
    (T.parent_ancestor c) (by intro he; have := congrArg Fin.val he; omega)
    (T.parent_ancestor v) (by intro he; have := congrArg Fin.val he; omega))

theorem parent_four_of_branch (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hg : ¬ Embeds (Shape.fork 0 4 1).tree T)
    {w : Fin T.n} (hw : T.Branch w) (v : Fin T.n) :
    T.parent (T.parent (T.parent (T.parent v))) = T.root := by
  let d := T.parent v
  let c := T.parent d
  let b := T.parent c
  let a := T.parent b
  change a = T.root
  by_contra hn
  have ha : a.val ≠ 0 := fun he => hn (Fin.ext he)
  have h₁ : a.val ≤ b.val := T.parent_le b
  have h₂ : b.val ≤ c.val := T.parent_le c
  have h₃ : c.val ≤ d.val := T.parent_le d
  have h₄ : d.val ≤ v.val := T.parent_le v
  have hrootb : T.root ≠ a := Ne.symm hn
  have hb : b.val ≠ 0 := by omega
  have hc : c.val ≠ 0 := by omega
  have hd : d.val ≠ 0 := by omega
  have hv : v.val ≠ 0 := by omega
  have hab : a.val < b.val := T.decreases b hb
  have hbc : b.val < c.val := T.decreases c hc
  have hcd : c.val < d.val := T.decreases d hd
  have hdv : d.val < v.val := T.decreases v hv
  have ha0 : T.root ≠ a := hrootb
  have habA := T.parent_ancestor b
  have hbcA := T.parent_ancestor c
  have hcdA := T.parent_ancestor d
  have hdvA := T.parent_ancestor v
  have hav := T.ancestor_trans (T.ancestor_trans (T.ancestor_trans habA hbcA) hcdA) hdvA
  by_cases hw0 : w = T.root
  · have hw' : T.Branch T.root := hw0 ▸ hw
    exact hg (T.F041_of_chain hw' (T.root_ancestor a) ha0
      habA (by intro he; have := congrArg Fin.val he; omega)
      hbcA (by intro he; have := congrArg Fin.val he; omega)
      hcdA (by intro he; have := congrArg Fin.val he; omega))
  by_cases hwv : Ancestor T w v
  · have hwa : Ancestor T w a := by
      rcases T.common_ancestors_comparable hwv hav with h|h
      · exact h
      · rcases T.noF2_branch_ancestors hf hw a h with he|he
        · exact False.elim (hn he)
        · rw [he]; exact T.ancestor_refl _
    have hwb := T.ancestor_trans hwa habA
    exact hg (T.F041_of_chain hw hwb
      (by
        have hh := T.ancestor_le hwa
        intro he
        have he' := congrArg Fin.val he
        omega)
      hbcA (by intro he; have := congrArg Fin.val he; omega)
      hcdA (by intro he; have := congrArg Fin.val he; omega)
      hdvA (by intro he; have := congrArg Fin.val he; omega))
  · by_cases hvw : Ancestor T v w
    · rcases T.noF2_branch_ancestors hf hw v hvw with he|he
      · have hh := congrArg Fin.val he
        change v.val = 0 at hh
        omega
      · exact False.elim (hwv (by rw [he]; exact T.ancestor_refl _))
    · have hinc : T.Incomp w v := ⟨hwv,hvw⟩
      have hl := T.noF2_outside_lca hf hw hinc
      have hv0 : v ≠ T.root := fun he => hv (by simpa [RootedTree.root] using congrArg Fin.val he)
      have hr : T.Branch T.root := ⟨w,v,Ne.symm hw0,Ne.symm hv0,hl⟩
      exact hg (T.F041_of_chain hr (T.root_ancestor a) ha0
        habA (by intro he; have := congrArg Fin.val he; omega)
        hbcA (by intro he; have := congrArg Fin.val he; omega)
        hcdA (by intro he; have := congrArg Fin.val he; omega))


theorem chainTree_or_branch (T : RootedTree) :
    (∀ u v, Ancestor T u v ∨ Ancestor T v u) ∨ ∃ w, T.Branch w := by
  classical
  by_cases h : ∀ u v, Ancestor T u v ∨ Ancestor T v u
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨u,v,hu,hv⟩ := h
    obtain ⟨w,hw⟩ := T.lca_exists u v
    obtain ⟨hn,hm⟩ := lca_proper_of_incomp hw ⟨hu,hv⟩
    exact ⟨w,u,v,hn,hm,hw⟩

theorem root_children_le_one (T : RootedTree) (hr : ¬ T.Branch T.root) :
    (T.children T.root).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hn
  obtain ⟨ha0,ha'⟩ := (T.mem_children a T.root).mp ha
  obtain ⟨hb0,hb'⟩ := (T.mem_children b T.root).mp hb
  have hl : IsLCA T T.root a b := by
    simpa only [ha'] using T.siblings_lca (ha'.trans hb'.symm) hn
  exact hr ⟨a,b,Ne.symm ha0,Ne.symm hb0,hl⟩

theorem size_of_parent_three (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hp : ∀ v, T.parent (T.parent (T.parent v)) = T.root) :
    T.n ≤ 15 := by
  classical
  have h0 : (T.ball 0).card ≤ 1 := by simp [ball]
  have h1 := T.ball_step hs 0
  have h2 := T.ball_step hs 1
  have h3 := T.ball_step hs 2
  have hb : (T.ball 3).card ≤ 15 := by
    change (T.ball 3).card ≤ 1+2*(T.ball 2).card at h3
    change (T.ball 2).card ≤ 1+2*(T.ball 1).card at h2
    change (T.ball 1).card ≤ 1+2*(T.ball 0).card at h1
    omega
  have hh : (Finset.univ : Finset (Fin T.n)) ⊆ T.ball 3 := by
    intro v _
    exact T.mem_ball_of_iterate 3 v (hp v)
  have hc := (Finset.card_le_card hh).trans hb
  simpa only [Finset.card_univ,Fintype.card_fin] using hc

theorem size_of_parent_four_root_unary (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hr : ¬ T.Branch T.root)
    (hp : ∀ v, T.parent (T.parent (T.parent (T.parent v))) = T.root) :
    T.n ≤ 16 := by
  classical
  have h0 : (T.sphere 0).card ≤ 1 := by simp [sphere]
  have h1 : (T.sphere 1).card ≤ 1 := by
    have hh := T.children_union_le_one (T.sphere 0) (by
      intro p hp'
      have he : p = T.root := by simpa [sphere] using hp'
      simpa only [he] using T.root_children_le_one hr)
    change (T.sphere 1).card ≤ (T.sphere 0).card at hh
    omega
  have h2 : (T.sphere 2).card ≤ 2 := by
    have hh := T.children_union_bound hs (T.sphere 1)
    change (T.sphere 2).card ≤ 2*(T.sphere 1).card at hh
    omega
  have h3 : (T.sphere 3).card ≤ 4 := by
    have hh := T.children_union_bound hs (T.sphere 2)
    change (T.sphere 3).card ≤ 2*(T.sphere 2).card at hh
    omega
  have h4 : (T.sphere 4).card ≤ 8 := by
    have hh := T.children_union_bound hs (T.sphere 3)
    change (T.sphere 4).card ≤ 2*(T.sphere 3).card at hh
    omega
  let U := (((T.sphere 0 ∪ T.sphere 1) ∪ T.sphere 2) ∪ T.sphere 3) ∪ T.sphere 4
  have hh : (Finset.univ : Finset (Fin T.n)) ⊆ U := by
    intro v _
    obtain ⟨j,hj,hv⟩ := T.exists_sphere_of_iterate 4 v (hp v)
    interval_cases j <;> simp_all [U]
  have hc := Finset.card_le_card hh
  have hu1 := Finset.card_union_le (T.sphere 0) (T.sphere 1)
  have hu2 := Finset.card_union_le (T.sphere 0 ∪ T.sphere 1) (T.sphere 2)
  have hu3 := Finset.card_union_le ((T.sphere 0 ∪ T.sphere 1) ∪ T.sphere 2) (T.sphere 3)
  have hu4 := Finset.card_union_le (((T.sphere 0 ∪ T.sphere 1) ∪ T.sphere 2) ∪ T.sphere 3) (T.sphere 4)
  change (Finset.univ : Finset (Fin T.n)).card ≤ U.card at hc
  dsimp only [U] at hc
  rw [Finset.card_univ,Fintype.card_fin] at hc
  omega

theorem nonchain_small (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hg : ¬ Embeds (Shape.fork 0 4 1).tree T)
    (hn : ¬ ∀ u v, Ancestor T u v ∨ Ancestor T v u) :
    T.n ≤ 16 := by
  rcases T.chainTree_or_branch with hc|⟨w,hw⟩
  · exact False.elim (hn hc)
  by_cases hr : T.Branch T.root
  · have hh := T.size_of_parent_three hs (T.parent_three_of_root_branch hg hr)
    omega
  · exact T.size_of_parent_four_root_unary hs hr (T.parent_four_of_branch hf hg hw)

end WeakTree3.RootedTree
