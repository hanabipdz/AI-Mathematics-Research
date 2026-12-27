import Tree3Mixed

/-! Structural restrictions for row III-2, for arbitrary finite rooted
 trees. The third forbidden shape is C(2,1,1), not C(1,1,2). -/
set_option maxHeartbeats 2000000

namespace WeakTree3.RootedTree

theorem strict_ancestor_val (T : RootedTree) {x y : Fin T.n}
    (h : Ancestor T x y) (hne : x ≠ y) : x.val < y.val := by
  have hl := T.ancestor_le h
  have he : x.val ≠ y.val := fun e => hne (Fin.ext e)
  omega

theorem incomp_desc_right {T : RootedTree} {w z u : Fin T.n}
    (h : T.Incomp w z) (hu : Ancestor T z u) : T.Incomp w u := by
  constructor
  · intro hw
    rcases T.common_ancestors_comparable hw hu with h'|h'
    · exact h.1 h'
    · exact h.2 h'
  · intro hw; exact h.2 (T.ancestor_trans hu hw)

-- Six selected vertices in an arbitrary target give C(2,1,1).
theorem C211_of_long_inner (T : RootedTree) (r s w u u' v : Fin T.n)
    (nrs : r ≠ s) (nrw : r ≠ w) (nwu : w ≠ u) (nwv : w ≠ v)
    (nu : u ≠ u') (hsw : IsLCA T r s w)
    (huv : IsLCA T w u v) (huu' : Ancestor T u u') :
    Embeds (Double.tree 2 1 1) T := by
  have hsu := lca_extend_right hsw nrw huv.1
  have hsv := lca_extend_right hsw nrw huv.2.1
  have hsu' := lca_extend_right hsu (by
    have h₁ := strict_ancestor_val T hsw.2.1 nrw
    have h₂ := strict_ancestor_val T huv.1 nwu
    intro h; have := congrArg Fin.val h; omega) huu'
  have hu'v := lca_extend_left huv nwu huu'
  have hrw := hsw.2.1
  have hru := T.ancestor_trans hrw huv.1
  have hrv := T.ancestor_trans hrw huv.2.1
  have hru' := T.ancestor_trans hru huu'
  have hwu' := T.ancestor_trans huv.1 huu'
  have h₁ := strict_ancestor_val T hsw.1 nrs
  have h₂ := strict_ancestor_val T hrw nrw
  have h₃ := strict_ancestor_val T huv.1 nwu
  have h₄ := strict_ancestor_val T huv.2.1 nwv
  have h₅ := strict_ancestor_val T huu' nu
  have nsw := incomp_ne (proper_lca_incomp hsw nrs nrw)
  have nsu := incomp_ne (proper_lca_incomp hsu nrs (by intro h; have := congrArg Fin.val h; omega))
  have nsv := incomp_ne (proper_lca_incomp hsv nrs (by intro h; have := congrArg Fin.val h; omega))
  have nsu' := incomp_ne (proper_lca_incomp hsu' nrs (by intro h; have := congrArg Fin.val h; omega))
  have nuv := incomp_ne (proper_lca_incomp huv nwu nwv)
  have nu'v := incomp_ne (proper_lca_incomp hu'v (by intro h; have := congrArg Fin.val h; omega) nwv)
  let f : Fin (Double.size 2 1 1) → Fin T.n := ![r,s,w,u,u',v]
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have heq := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp_all [f] <;> omega
  · intro i j he
    have hh := (Double.ancestor_iff 2 1 1 i j).mp he
    fin_cases i <;> fin_cases j <;> simp [Double.rel] at hh <;>
      simp_all [f,T.ancestor_refl,hsw.1,hrw,huv.1,huv.2.1,huu',hru,hrv,hru',hwu']
  · intro z i j hl hn
    rcases Double.lca_incomp 2 1 1 z i j hl hn with ⟨hz,h⟩|⟨hz,h⟩ <;>
      fin_cases z <;> fin_cases i <;> fin_cases j <;>
      simp at hz h <;>
      simp_all [f,hsw,hsu,hsv,hsu',huv,hu'v,lca_symm hsw,lca_symm hsu,
        lca_symm hsv,lca_symm hsu',lca_symm huv,lca_symm hu'v]

-- A nonroot fork with a side branch must have exactly its two leaf
-- children below it: a longer arm creates the forbidden C(2,1,1).
theorem III2_minimal_inner (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hd : ¬ Embeds (Double.tree 2 1 1) T) {w s : Fin T.n}
    (hw0 : w ≠ T.root) (hw : T.Branch w) (hws : T.Incomp w s) :
    ∃ x y, T.Leaf x ∧ T.Leaf y ∧ x ≠ y ∧ IsLCA T w x y ∧
      ∀ u, Ancestor T w u → u=w ∨ u=x ∨ u=y := by
  obtain ⟨x,y,hx,hy,hxy,hl,hcov⟩ := III1_inner_cover T hs hf hw0 hw
  have hp := lca_proper_of_incomp hl (distinct_leaves_incomp hx hy hxy)
  have hr := lca_symm (noF2_outside_lca T hf hw hws)
  have hsr := lca_proper_of_incomp hr (incomp_symm hws)
  refine ⟨x,y,hx,hy,hxy,hl,?_⟩
  intro u hu
  by_cases he : u=w
  · exact Or.inl he
  rcases hcov u hu with hux|huy
  · by_cases hex : u=x
    · exact Or.inr (Or.inl hex)
    · have hsmall : IsLCA T w u y := ⟨hu,hl.2.1,fun a hau hay => hl.2.2 a (T.ancestor_trans hau hux) hay⟩
      exact False.elim (hd (C211_of_long_inner T T.root s w u x y hsr.1 hsr.2 (Ne.symm he) hp.2 hex hr hsmall hux))
  · by_cases hey : u=y
    · exact Or.inr (Or.inr hey)
    · have hsmall : IsLCA T w u x := ⟨hu,hl.1,fun a hau hax => hl.2.2 a hax (T.ancestor_trans hau huy)⟩
      exact False.elim (hd (C211_of_long_inner T T.root s w u y x hsr.1 hsr.2 (Ne.symm he) hp.1 hey hr hsmall huy))

-- If the vertices outside w's subtree do not form a chain, their
-- fork is itself a nonroot branch. No third branch at root is possible.
theorem III2_second_branch (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    {w a b : Fin T.n} (hw : T.Branch w) (hwa : T.Incomp w a)
    (hwb : T.Incomp w b) (hab : T.Incomp a b) :
    ∃ z, z ≠ T.root ∧ T.Branch z ∧ T.Incomp w z ∧
      ∀ v, T.Incomp w v → Ancestor T z v := by
  obtain ⟨z,hz⟩ := T.lca_exists a b
  have hp := lca_proper_of_incomp hz hab
  have hwa' := noF2_outside_lca T hf hw hwa
  have hwb' := noF2_outside_lca T hf hw hwb
  have hza : z ≠ T.root := by
    intro he
    exact hs (star_of_three_branches T T.root w a b
      (lca_proper_of_incomp hwa' hwa).1 (lca_proper_of_incomp hwa' hwa).2
      (lca_proper_of_incomp hwb' hwb).2 hwa' hwb' (by simpa [he] using hz))
  have hzw : T.Incomp w z := by
    constructor
    · intro h; exact hwa.1 (T.ancestor_trans h hz.1)
    · intro h
      have hr := hwa'.2.2 z h hz.1
      exact hza (T.ancestor_antisymm hr (T.root_ancestor z))
  have hbz : T.Branch z := ⟨a,b,hp.1,hp.2,hz⟩
  refine ⟨z,hza,hbz,hzw,?_⟩
  intro v hv
  by_contra hnot
  have hvz : ¬ Ancestor T v z := by
    intro h
    rcases noF2_branch_ancestors T hf hbz v h with he|he
    · exact hv.2 (by rw [he]; exact T.root_ancestor w)
    · exact hnot (by rw [he]; exact T.ancestor_refl _)
  have hzi : T.Incomp z v := ⟨hnot,hvz⟩
  have hwz := noF2_outside_lca T hf hw hzw
  have hwv := noF2_outside_lca T hf hw hv
  have hzv := noF2_outside_lca T hf hbz hzi
  exact hs (star_of_three_branches T T.root w z v
    (lca_proper_of_incomp hwz hzw).1 (lca_proper_of_incomp hwz hzw).2
    (lca_proper_of_incomp hwv hv).2 hwz hwv hzv)

-- Exhaustive structural cover. In the first alternative, all outsiders
-- form one chain. In the second, both inner forks are minimal.
theorem III2_cover (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hd : ¬ Embeds (Double.tree 2 1 1) T) (hq : Embeds Shape.q.tree T) :
    ∃ w x y, w ≠ T.root ∧ T.Leaf x ∧ T.Leaf y ∧ x ≠ y ∧ IsLCA T w x y ∧
      (∀ u, Ancestor T w u → u=w ∨ u=x ∨ u=y) ∧
      (∃ s, T.Incomp w s) ∧
      ((∀ a b, T.Incomp w a → T.Incomp w b → Ancestor T a b ∨ Ancestor T b a) ∨
       ∃ z u v, z ≠ T.root ∧ T.Incomp w z ∧ T.Leaf u ∧ T.Leaf v ∧ u ≠ v ∧
         IsLCA T z u v ∧ (∀ q, Ancestor T z q → q=z ∨ q=u ∨ q=v) ∧
         (∀ q, T.Incomp w q → Ancestor T z q)) := by
  obtain ⟨w,s,hw0,hw,hws⟩ := Q_branch_witness T hq
  obtain ⟨x,y,hx,hy,hxy,hl,hcov⟩ := III2_minimal_inner T hs hf hd hw0 hw hws
  refine ⟨w,x,y,hw0,hx,hy,hxy,hl,hcov,⟨s,hws⟩,?_⟩
  classical
  by_cases hc : ∀ a b, T.Incomp w a → T.Incomp w b → Ancestor T a b ∨ Ancestor T b a
  · exact Or.inl hc
  · right
    push_neg at hc
    obtain ⟨a,b,ha,hb,hab₁,hab₂⟩ := hc
    obtain ⟨z,hz0,hzb,hwz,hzc⟩ := III2_second_branch T hs hf hw ha hb ⟨hab₁,hab₂⟩
    obtain ⟨u,v,hu,hv,huv,hzl,hzcover⟩ := III2_minimal_inner T hs hf hd hz0 hzb (incomp_symm hwz)
    exact ⟨z,u,v,hz0,hwz,hu,hv,huv,hzl,hzcover,hzc⟩

end WeakTree3.RootedTree
