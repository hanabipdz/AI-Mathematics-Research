import Tree3ForkWitnesses

/-! Deep trees in the S3,F(2,1,1),F(0,3,2) case.
A deepest spine has at most one extra leaf at the root and one at
its first child. The shallow alternative has at most fifteen vertices. -/
set_option maxHeartbeats 4000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3.RootedTree

theorem lca_shorten_left (T : RootedTree) {w x y x' : Fin T.n}
    (hl : IsLCA T w x y) (hw : Ancestor T w x') (hx : Ancestor T x' x) :
    IsLCA T w x' y :=
  ⟨hw,hl.2.1,fun z hz hy => hl.2.2 z (T.ancestor_trans hz hx) hy⟩

theorem lca_shorten_right (T : RootedTree) {w x y y' : Fin T.n}
    (hl : IsLCA T w x y) (hw : Ancestor T w y') (hy : Ancestor T y' y) :
    IsLCA T w x y' :=
  lca_symm (T.lca_shorten_left (lca_symm hl) hw hy)

-- The first branch on the path to x must be at root or its child s.
theorem branch_on_spine (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T) {s x w : Fin T.n}
    (hs : s ∈ T.children T.root) (hsx : Ancestor T s x)
    (hw : T.Branch w) (hwx : Ancestor T w x) :
    w = T.root ∨ w = s := by
  obtain ⟨hs0,hps⟩ := (T.mem_children s T.root).mp hs
  rcases T.common_ancestors_comparable hwx hsx with hws|hsw
  · by_cases he : w = s
    · exact Or.inr he
    · have hh := T.ancestor_to_parent hws he
      rw [hps] at hh
      exact Or.inl (T.ancestor_antisymm hh (T.root_ancestor _))
  · rcases T.noF2_branch_ancestors hf hw s hsw with he|he
    · exact False.elim (hs0 he)
    · exact Or.inr he.symm

theorem deep_off_spine (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hg : ¬ Embeds (Shape.fork 0 3 2).tree T)
    {s t z x : Fin T.n} (hs : s ∈ T.children T.root)
    (hst : Ancestor T s t) (nst : s ≠ t)
    (htz : Ancestor T t z) (ntz : t ≠ z)
    (hzx : Ancestor T z x) (nzx : z ≠ x) (hx : T.Leaf x)
    {u : Fin T.n} (hu : ¬ Ancestor T u x) :
    (IsLCA T T.root x u ∨ IsLCA T s x u) ∧ T.Leaf u := by
  have hxu : ¬ Ancestor T x u := by
    intro h
    exact hu (by rw [hx u h]; exact T.ancestor_refl _)
  obtain ⟨w,hw⟩ := T.lca_exists x u
  obtain ⟨nwx,nwu⟩ := lca_proper_of_incomp hw ⟨hxu,hu⟩
  have hwb : T.Branch w := ⟨x,u,nwx,nwu,hw⟩
  have hsx := T.ancestor_trans (T.ancestor_trans hst htz) hzx
  have hcases := T.branch_on_spine hf hs hsx hwb hw.1
  have hwt : Ancestor T w t := by
    rcases hcases with he|he
    · rw [he]; exact T.root_ancestor _
    · rw [he]; exact hst
  have hws : w ≠ t := by
    have hh := strict_ancestor_val T hst nst
    have hs0 := ((T.mem_children s T.root).mp hs).1
    have hh' := strict_ancestor_val T (T.root_ancestor s) (Ne.symm hs0)
    rcases hcases with he|he <;> intro he'
    · have h := congrArg Fin.val (he.symm.trans he')
      change 0 = t.val at h
      change 0 < s.val at hh'
      omega
    · have h := congrArg Fin.val (he.symm.trans he')
      omega
  have hl := T.lca_shorten_left hw hwt (T.ancestor_trans htz hzx)
  have hleaf : T.Leaf u := by
    intro v huv
    by_contra hn
    exact hg (T.F032_of_chains hws nwu hl htz ntz hzx nzx huv (Ne.symm hn))
  rcases hcases with he|he
  · exact ⟨Or.inl (by simpa only [he] using hw),hleaf⟩
  · exact ⟨Or.inr (by simpa only [he] using hw),hleaf⟩

theorem off_spine_unique (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    {x w u v : Fin T.n}
    (hu : IsLCA T w x u) (hv : IsLCA T w x v)
    (nwx : w ≠ x) (nwu : w ≠ u) (nwv : w ≠ v)
    (hleaf : ∀ z, ¬ Ancestor T z x → T.Leaf z) : u = v := by
  by_contra hn
  have hiu := proper_lca_incomp hu nwx nwu
  have hiv := proper_lca_incomp hv nwx nwv
  have hl : IsLCA T w u v := by
    refine ⟨hu.2.1,hv.2.1,?_⟩
    intro z hzu hzv
    rcases T.common_ancestors_comparable hzu hu.2.1 with hzw|hwz
    · exact hzw
    by_cases he : z = w
    · rw [he]; exact T.ancestor_refl _
    have hzx : ¬ Ancestor T z x := by
      intro h
      exact he (T.ancestor_antisymm (hu.2.2 z h hzu) hwz)
    have hz := hleaf z hzx
    exact False.elim (hn ((hz u hzu).trans (hz v hzv).symm))
  exact hs (star_of_three_branches T w x u v nwx nwu nwv hu hv hl)

theorem deep_spine_exists (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hg : ¬ Embeds (Shape.fork 0 3 2).tree T)
    (hd : ¬ ∀ v, T.parent (T.parent (T.parent v)) = T.root) :
    ∃ s t z x, s ∈ T.children T.root ∧
      Ancestor T s t ∧ s ≠ t ∧ Ancestor T t z ∧ t ≠ z ∧
      Ancestor T z x ∧ z ≠ x ∧ T.Leaf x ∧
      (∀ u, ¬ Ancestor T u x → T.Leaf u) ∧
      (∀ u, ¬ Ancestor T u x → IsLCA T T.root x u ∨ IsLCA T s x u) := by
  classical
  push_neg at hd
  obtain ⟨v,hv⟩ := hd
  let z := T.parent v
  let t := T.parent z
  let a := T.parent t
  have ha : a ≠ T.root := hv
  have ha0 : a.val ≠ 0 := fun he => ha (Fin.ext he)
  have ht0 : t.val ≠ 0 := by have hh : a.val ≤ t.val := T.parent_le t; omega
  have hz0 : z.val ≠ 0 := by have hh : t.val ≤ z.val := T.parent_le z; omega
  have hv0 : v.val ≠ 0 := by have hh : z.val ≤ v.val := T.parent_le v; omega
  have hat : a.val < t.val := T.decreases t ht0
  have htz' : t.val < z.val := T.decreases z hz0
  have hzv' : z.val < v.val := T.decreases v hv0
  have hra : Ancestor T T.root a := T.root_ancestor _
  have hra' : T.root ≠ a := Ne.symm ha
  obtain ⟨s,hsc,hsa⟩ := T.child_on_path hra hra'
  obtain ⟨x,hx,hvx⟩ := T.leaf_above v
  have hst := T.ancestor_trans hsa (T.parent_ancestor t)
  have nst : s ≠ t := by
    have hh := T.ancestor_le hsa
    intro he
    have := congrArg Fin.val he
    omega
  have htz := T.parent_ancestor z
  have ntz : t ≠ z := by intro he; have := congrArg Fin.val he; omega
  have hzx := T.ancestor_trans (T.parent_ancestor v) hvx
  have nzx : z ≠ x := by
    have hh := T.ancestor_le hvx
    intro he
    have := congrArg Fin.val he
    omega
  have hc (u : Fin T.n) (hu : ¬ Ancestor T u x) :=
    T.deep_off_spine hf hg hsc hst nst htz ntz hzx nzx hx hu
  exact ⟨s,t,z,x,hsc,hst,nst,htz,ntz,hzx,nzx,hx,
    fun u hu => (hc u hu).2,fun u hu => (hc u hu).1⟩

end WeakTree3.RootedTree
