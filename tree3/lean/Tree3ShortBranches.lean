import Tree3Layouts

/-! Restrictions on the branches of a tree avoiding S3, F211 and F131.
The proofs below use actual ancestor chains in the original tree. -/
set_option maxHeartbeats 4000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3.RootedTree

theorem rankIn_lt_val {n : Nat} (C : Finset (Fin n)) {u v : Fin n}
    (hu : u ∈ C) (hv : v ∈ C) (h : rankIn C u hu < rankIn C v hv) :
    u.val < v.val := by
  by_contra hn
  have hh := (rankIn_le_iff C v u hv hu).mpr (by omega)
  omega

theorem arm_card_le_two_of_noF131 (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 1 3 1).tree T) {w x y : Fin T.n}
    (hw : w ≠ T.root) (hx : w ≠ x) (hy : w ≠ y)
    (hl : IsLCA T w x y) : (T.arm w x).card ≤ 2 := by
  classical
  by_contra hn
  let C := T.arm w x
  have hc : 2 < C.card := by change 2 < (T.arm w x).card; omega
  obtain ⟨a,ha,ha'⟩ := rankIn_surj C 0 (by omega)
  obtain ⟨b,hb,hb'⟩ := rankIn_surj C 1 (by omega)
  obtain ⟨c,hc',hc''⟩ := rankIn_surj C 2 hc
  have hab' : a.val < b.val := rankIn_lt_val C ha hb (by omega)
  have hbc' : b.val < c.val := rankIn_lt_val C hb hc' (by omega)
  have ha0 := (T.mem_arm w x a).mp ha
  have hb0 := (T.mem_arm w x b).mp hb
  have hc0 := (T.mem_arm w x c).mp hc'
  have hwa : Ancestor T w a := by
    rcases T.common_ancestors_comparable hl.1 ha0.1 with h|h
    · exact h
    · exact False.elim (ha0.2 h)
  have nwa : w ≠ a := by
    intro he
    exact ha0.2 (by rw [he]; exact T.ancestor_refl _)
  have hab := (ancestor_iff_le_of_common ha0.1 hb0.1).mpr (by omega)
  have hbc := (ancestor_iff_le_of_common hb0.1 hc0.1).mpr (by omega)
  have hly := T.lca_shorten_left hl hwa ha0.1
  exact hf (T.F131_of_chains hw nwa hy hly hab
    (fun he => by have := congrArg Fin.val he; omega) hbc
    (fun he => by have := congrArg Fin.val he; omega))

theorem nonroot_branch_is_child (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T) {w : Fin T.n}
    (hw : T.Branch w) (hn : w ≠ T.root) : w ∈ T.children T.root := by
  apply (T.mem_children _ _).mpr
  refine ⟨hn,?_⟩
  rcases T.noF2_branch_ancestors hf hw (T.parent w) (T.parent_ancestor w) with h|h
  · exact h
  · exact False.elim (T.child_parent_ne hn h)

-- Every nonroot branching vertex has two arms of at most two vertices.
theorem short_inner_cover (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hg : ¬ Embeds (Shape.fork 1 3 1).tree T)
    {w : Fin T.n} (hw : T.Branch w) (hw0 : w ≠ T.root) :
    ∃ x y, T.Leaf x ∧ T.Leaf y ∧ x ≠ y ∧ IsLCA T w x y ∧
      (T.arm w x).card ≤ 2 ∧ (T.arm w y).card ≤ 2 ∧
      (∀ v, Ancestor T w v → Ancestor T v x ∨ Ancestor T v y) := by
  obtain ⟨x,y,hx,hy,hxy,hxy',hcov⟩ := T.III1_inner_cover hs hf hw0 hw
  have h := lca_proper_of_incomp hxy' (distinct_leaves_incomp hx hy hxy)
  exact ⟨x,y,hx,hy,hxy,hxy',T.arm_card_le_two_of_noF131 hg hw0 h.1 h.2 hxy',
    T.arm_card_le_two_of_noF131 hg hw0 h.2 h.1 (lca_symm hxy'),hcov⟩

end WeakTree3.RootedTree

namespace WeakTree3.RootedTree

-- The two chains below a branching vertex, with their common vertex
-- omitted from both chains.
structure Spoke (T : RootedTree) (k : Nat := 2) where
  w : Fin T.n
  nw : w ≠ T.root
  L : Finset (Fin T.n)
  R : Finset (Fin T.n)
  lp : 0 < L.card
  rp : 0 < R.card
  sorted : R.card ≤ L.card
  lsmall : L.card ≤ k
  rsmall : R.card ≤ k
  belowL : ∀ u ∈ L, Ancestor T w u ∧ w ≠ u
  belowR : ∀ u ∈ R, Ancestor T w u ∧ w ≠ u
  chainL : ∀ u ∈ L, ∀ v ∈ L, (Ancestor T u v ↔ u.val ≤ v.val)
  chainR : ∀ u ∈ R, ∀ v ∈ R, (Ancestor T u v ↔ u.val ≤ v.val)
  cross : ∀ u ∈ L, ∀ v ∈ R, T.Incomp u v
  cover : ∀ u, Ancestor T w u → u = w ∨ u ∈ L ∨ u ∈ R

namespace Spoke
variable {T : RootedTree} {k : Nat}

theorem branch (P : Spoke T k) : T.Branch P.w := by
  classical
  obtain ⟨x,hx⟩ := Finset.card_pos.mp P.lp
  obtain ⟨y,hy⟩ := Finset.card_pos.mp P.rp
  have hx' := P.belowL x hx
  have hy' := P.belowR y hy
  obtain ⟨z,hz⟩ := T.lca_exists x y
  have hwz := hz.2.2 P.w hx'.1 hy'.1
  have he : z = P.w := by
    rcases P.cover z hwz with he|he|he
    · exact he
    · exact False.elim ((P.cross z he y hy).1 hz.2.1)
    · exact False.elim ((P.cross x hx z he).2 hz.1)
  exact ⟨x,y,(P.belowL x hx).2,(P.belowR y hy).2,he ▸ hz⟩

end Spoke
end WeakTree3.RootedTree

namespace WeakTree3.RootedTree
namespace Spoke

theorem of_leaf_cover_exact (T : RootedTree) {w x y : Fin T.n}
    (hw : w ≠ T.root) (hx : T.Leaf x) (hy : T.Leaf y) (hxy : x ≠ y)
    (hl : IsLCA T w x y)
    (hx' : (T.arm w x).card ≤ k) (hy' : (T.arm w y).card ≤ k)
    (hc : ∀ u, Ancestor T w u → Ancestor T u x ∨ Ancestor T u y)
    (hs : (T.arm w y).card ≤ (T.arm w x).card) :
    ∃ P : Spoke T k, P.w = w ∧ P.L = T.arm w x ∧ P.R = T.arm w y := by
  classical
  have hp := lca_proper_of_incomp hl (distinct_leaves_incomp hx hy hxy)
  have below {a u : Fin T.n} (hwa : Ancestor T w a) (hu : u ∈ T.arm w a) :
      Ancestor T w u ∧ w ≠ u := by
    have h := (T.mem_arm w a u).mp hu
    rcases T.common_ancestors_comparable hwa h.1 with h'|h'
    · exact ⟨h',fun he => h.2 (by rw [← he]; exact T.ancestor_refl _)⟩
    · exact False.elim (h.2 h')
  have pos {a : Fin T.n} (hwa : Ancestor T w a) (hne : w ≠ a) :
      0 < (T.arm w a).card := by
    apply Finset.card_pos.mpr
    refine ⟨a,(T.mem_arm _ _ _).mpr ⟨T.ancestor_refl _,?_⟩⟩
    intro h
    exact hne (T.ancestor_antisymm hwa h)
  refine ⟨{ w := w, nw := hw, L := T.arm w x, R := T.arm w y, lp := pos hl.1 hp.1, rp := pos hl.2.1 hp.2, sorted := hs, lsmall := hx', rsmall := hy', belowL := ?_, belowR := ?_, chainL := ?_, chainR := ?_, cross := ?_, cover := ?_ },rfl,rfl,rfl⟩
  · intro u hu; exact below hl.1 hu
  · intro u hu; exact below hl.2.1 hu
  · intro u hu v hv
    exact ancestor_iff_le_of_common ((T.mem_arm _ _ _).mp hu).1
      ((T.mem_arm _ _ _).mp hv).1
  · intro u hu v hv
    exact ancestor_iff_le_of_common ((T.mem_arm _ _ _).mp hu).1
      ((T.mem_arm _ _ _).mp hv).1
  · intro u hu v hv
    have h := (T.mem_arm _ _ _).mp hu
    have h' := (T.mem_arm _ _ _).mp hv
    exact ⟨fun huv => h.2 (hl.2.2 u h.1 (T.ancestor_trans huv h'.1)),
      fun hvu => h'.2 (hl.2.2 v (T.ancestor_trans hvu h.1) h'.1)⟩
  · intro u hu
    by_cases he : u = w
    · exact Or.inl he
    have hn : ¬ Ancestor T u w := fun h => he (T.ancestor_antisymm h hu)
    rcases hc u hu with h|h
    · exact Or.inr (Or.inl ((T.mem_arm _ _ _).mpr ⟨h,hn⟩))
    · exact Or.inr (Or.inr ((T.mem_arm _ _ _).mpr ⟨h,hn⟩))

theorem of_leaf_cover (T : RootedTree) {w x y : Fin T.n}
    (hw : w ≠ T.root) (hx : T.Leaf x) (hy : T.Leaf y) (hxy : x ≠ y)
    (hl : IsLCA T w x y)
    (hx' : (T.arm w x).card ≤ k) (hy' : (T.arm w y).card ≤ k)
    (hc : ∀ u, Ancestor T w u → Ancestor T u x ∨ Ancestor T u y)
    (hs : (T.arm w y).card ≤ (T.arm w x).card) :
    ∃ P : Spoke T k, P.w = w := by
  obtain ⟨P,hP,_,_⟩ := of_leaf_cover_exact T hw hx hy hxy hl hx' hy' hc hs
  exact ⟨P,hP⟩

end Spoke

theorem short_spoke_exists (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hg : ¬ Embeds (Shape.fork 1 3 1).tree T)
    {w : Fin T.n} (hw : T.Branch w) (hw0 : w ≠ T.root) :
    ∃ P : Spoke T, P.w = w := by
  classical
  obtain ⟨x,y,hx,hy,hxy,hl,hxs,hys,hcov⟩ := T.short_inner_cover hs hf hg hw hw0
  by_cases h : (T.arm w y).card ≤ (T.arm w x).card
  · exact Spoke.of_leaf_cover T hw0 hx hy hxy hl hxs hys hcov h
  · apply Spoke.of_leaf_cover T hw0 hy hx (Ne.symm hxy) (lca_symm hl) hys hxs
    · intro u hu
      exact Or.symm (hcov u hu)
    · omega

end WeakTree3.RootedTree
