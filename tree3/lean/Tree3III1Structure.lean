import Tree3RowIII1

/-! Two local forbidden-pattern lemmas for arbitrary parent-numbered trees.
The structural argument in V5-PROGRESS.md explains how to finish the
partition/isomorphism step without enumerating trees. -/
namespace WeakTree3
namespace RootedTree

def Branch (T : RootedTree) (w : Fin T.n) : Prop :=
  ∃ u v, w ≠ u ∧ w ≠ v ∧ IsLCA T w u v

-- F(2,1,1): two ancestors above a branch force the forbidden shape.
theorem F2_of_branch_chain (T : RootedTree) (r s w u v : Fin T.n)
    (hrs : Ancestor T r s) (hsw : Ancestor T s w)
    (nrs : r ≠ s) (nsw : s ≠ w) (nwu : w ≠ u) (nwv : w ≠ v)
    (huv : IsLCA T w u v) : Embeds (Shape.fork 2 1 1).tree T := by
  have hrw := T.ancestor_trans hrs hsw
  have hsu := T.ancestor_trans hsw huv.1
  have hsv := T.ancestor_trans hsw huv.2.1
  have hru := T.ancestor_trans hrs hsu
  have hrv := T.ancestor_trans hrs hsv
  have huv' := proper_lca_incomp huv nwu nwv
  have nuv := incomp_ne huv'
  have strict {a b : Fin T.n} (ha : Ancestor T a b) (hn : a ≠ b) : a.val < b.val := by
    have hl := T.ancestor_le ha
    have he : a.val ≠ b.val := fun e => hn (Fin.ext e)
    omega
  have h₁ := strict hrs nrs; have h₂ := strict hsw nsw
  have h₃ := strict huv.1 nwu; have h₄ := strict huv.2.1 nwv
  let f : Fin (Shape.fork 2 1 1).size → Fin T.n := (fun i => (if i.val = 0 then r else (if i.val = 1 then s else (if i.val = 2 then w else (if i.val = 3 then u else v)))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have heq := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp [f] at heq ⊢ <;> omega
  · intro i j he
    have h := (Shape.ancestor_iff _ _ _).mp he
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at h <;>
      simp_all [f,T.ancestor_refl,hrs,hsw,hrw,huv.1,huv.2.1,hsu,hsv,hru,hrv]
  · intro z i j hl hn
    rcases Shape.fork_lca_cases z i j hl with ⟨rfl,h⟩|⟨rfl,h⟩|⟨hz,hi,hj⟩
    · exact False.elim (hn.1 ((Shape.ancestor_iff _ _ _).mpr h))
    · exact False.elim (hn.2 ((Shape.ancestor_iff _ _ _).mpr h))
    · fin_cases z <;> fin_cases i <;> fin_cases j <;>
        simp [Shape.rel] at hz hi hj <;> simp_all [f,huv,lca_symm huv]

-- A nonroot branch must be immediately below the root in the ancestor order.
theorem noF2_branch_ancestors (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T) {w : Fin T.n}
    (hw : T.Branch w) : ∀ x, Ancestor T x w → x = T.root ∨ x = w := by
  intro x hx
  by_cases hr : x = T.root
  · exact Or.inl hr
  by_cases he : x = w
  · exact Or.inr he
  obtain ⟨u,v,hu,hv,hl⟩ := hw
  exact False.elim (hf (F2_of_branch_chain T T.root x w u v (T.root_ancestor x) hx (Ne.symm hr) he hu hv hl))

-- There cannot be two strictly nested nonroot branching vertices.
theorem noF2_nested_branches (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T) {w z : Fin T.n}
    (hw : w ≠ T.root) (hz : T.Branch z) (haw : Ancestor T w z) : w = z := by
  rcases noF2_branch_ancestors T hf hz w haw with h|h
  · exact False.elim (hw h)
  · exact h

-- If w is a nonroot branch and x is incomparable with w, their LCA is root.
theorem noF2_outside_lca (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T) {w x : Fin T.n}
    (hw : T.Branch w) (hx : T.Incomp w x) : IsLCA T T.root w x := by
  obtain ⟨r,hr⟩ := T.lca_exists w x
  rcases noF2_branch_ancestors T hf hw r hr.1 with he|he
  · simpa [he] using hr
  · exact False.elim (hx.1 (by simpa [he] using hr.2.1))

-- C(1,1,2): a two-vertex side chain and a fork in another branch.
theorem C112_of_side_chain (T : RootedTree) (r s t w u v : Fin T.n)
    (nrs : r ≠ s) (nrw : r ≠ w) (nst : s ≠ t) (nwu : w ≠ u) (nwv : w ≠ v)
    (hsw : IsLCA T r s w) (hst : Ancestor T s t) (huv : IsLCA T w u v) :
    Embeds (Double.tree 1 1 2) T := by
  have htw := lca_extend_left hsw nrs hst
  have hsu := lca_extend_right hsw nrw huv.1
  have hsv := lca_extend_right hsw nrw huv.2.1
  have htu := lca_extend_right htw nrw huv.1
  have htv := lca_extend_right htw nrw huv.2.1
  have strict {a b : Fin T.n} (ha : Ancestor T a b) (hn : a ≠ b) : a.val < b.val := by
    have hl := T.ancestor_le ha
    have he : a.val ≠ b.val := fun e => hn (Fin.ext e)
    omega
  have hrst := T.ancestor_trans hsw.1 hst
  have hru := T.ancestor_trans hsw.2.1 huv.1
  have hrv := T.ancestor_trans hsw.2.1 huv.2.1
  have h₁ := strict hsw.1 nrs; have h₂ := strict hsw.2.1 nrw
  have h₃ := strict hst nst; have h₄ := strict huv.1 nwu; have h₅ := strict huv.2.1 nwv
  have nsw := incomp_ne (proper_lca_incomp hsw nrs nrw)
  have ntw := incomp_ne (proper_lca_incomp htw (by intro h; have := congrArg Fin.val h; omega) nrw)
  have nsu := incomp_ne (proper_lca_incomp hsu nrs (by intro h; have := congrArg Fin.val h; omega))
  have nsv := incomp_ne (proper_lca_incomp hsv nrs (by intro h; have := congrArg Fin.val h; omega))
  have ntu := incomp_ne (proper_lca_incomp htu (by intro h; have := congrArg Fin.val h; omega) (by intro h; have := congrArg Fin.val h; omega))
  have ntv := incomp_ne (proper_lca_incomp htv (by intro h; have := congrArg Fin.val h; omega) (by intro h; have := congrArg Fin.val h; omega))
  have nuv := incomp_ne (proper_lca_incomp huv nwu nwv)
  let f : Fin (Double.size 1 1 2) → Fin T.n := ![r,s,t,w,u,v]
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have heq := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp [f] at heq ⊢ <;> omega
  · intro i j he
    have h := (Double.ancestor_iff 1 1 2 i j).mp he
    fin_cases i <;> fin_cases j <;> simp [Double.rel] at h <;>
      simp_all [f,T.ancestor_refl,hsw.1,hsw.2.1,hst,huv.1,huv.2.1,hrst,hru,hrv]
  · intro z i j hl hn
    rcases Double.lca_incomp 1 1 2 z i j hl hn with ⟨hz,h⟩|⟨hz,h⟩ <;>
      fin_cases z <;> fin_cases i <;> fin_cases j <;>
      simp at hz h <;>
      simp_all [f,hsw,htw,hsu,hsv,htu,htv,huv,lca_symm hsw,lca_symm htw,
        lca_symm hsu,lca_symm hsv,lca_symm htu,lca_symm htv,lca_symm huv]

-- Every vertex incomparable with a nonroot branch must be a leaf.
-- This is the critical additional exclusion for row III-1.
theorem III1_outside_leaf (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hd : ¬ Embeds (Double.tree 1 1 2) T) {w x : Fin T.n}
    (hw : T.Branch w) (hx : T.Incomp w x) : T.Leaf x := by
  intro t hxt
  by_contra hne
  obtain ⟨u,v,hu,hv,hl⟩ := hw
  have hwb : T.Branch w := ⟨u,v,hu,hv,hl⟩
  have hwx := noF2_outside_lca T hf hwb hx
  have hp := lca_proper_of_incomp hwx hx
  exact hd (C112_of_side_chain T T.root x t w u v hp.2 hp.1 (Ne.symm hne) hu hv (lca_symm hwx) hxt hl)

-- At most one outside vertex. If there were two, they would be distinct
-- leaves. Their LCA is either root (forbidden star) or a nonroot vertex
-- outside the inner fork, which cannot be a leaf.
theorem III1_outside_unique (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hd : ¬ Embeds (Double.tree 1 1 2) T) {w x y : Fin T.n}
    (hw : T.Branch w) (hx : T.Incomp w x) (hy : T.Incomp w y) : x = y := by
  by_contra hxy
  have hxleaf := III1_outside_leaf T hf hd hw hx
  have hyleaf := III1_outside_leaf T hf hd hw hy
  have hi := distinct_leaves_incomp hxleaf hyleaf hxy
  obtain ⟨z,hz⟩ := T.lca_exists x y
  have hp := lca_proper_of_incomp hz hi
  have hwx := noF2_outside_lca T hf hw hx
  have hwy := noF2_outside_lca T hf hw hy
  by_cases hr : z = T.root
  · exact hs (star_of_three_branches T T.root w x y
      (lca_proper_of_incomp hwx hx).1 (lca_proper_of_incomp hwx hx).2
      (lca_proper_of_incomp hwy hy).2 hwx hwy (by simpa [hr] using hz))
  · have hzinc : T.Incomp w z := by
      constructor
      · intro hwz; exact hx.1 (T.ancestor_trans hwz hz.1)
      · intro hzw
        have hzr := hwx.2.2 z hzw hz.1
        exact hr (T.ancestor_antisymm hzr (T.root_ancestor z))
    have hzleaf := III1_outside_leaf T hf hd hw hzinc
    exact hp.1 (hzleaf x hz.1).symm

-- The entire tree is root, the inner-fork descendant set, and at most
-- one outside leaf. This step needs no enumeration or size bound.
theorem III1_cover (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T) {w : Fin T.n}
    (hw : T.Branch w) (x : Fin T.n) : x = T.root ∨ Ancestor T w x ∨ T.Incomp w x := by
  by_cases h : Ancestor T w x
  · exact Or.inr (Or.inl h)
  by_cases h' : Ancestor T x w
  · rcases noF2_branch_ancestors T hf hw x h' with hr|he
    · exact Or.inl hr
    · exact False.elim (h (by rw [he]; exact T.ancestor_refl _))
  · exact Or.inr (Or.inr ⟨h,h'⟩)

end RootedTree
end WeakTree3

namespace WeakTree3.RootedTree

-- Any two distinct leaves below a nonroot branch have LCA exactly there.
theorem III1_inner_lca (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 2 1 1).tree T) {w x y : Fin T.n}
    (hw : w ≠ T.root) (hx : T.Leaf x) (hy : T.Leaf y) (hxy : x ≠ y)
    (hwx : Ancestor T w x) (hwy : Ancestor T w y) : IsLCA T w x y := by
  obtain ⟨z,hz⟩ := T.lca_exists x y
  have hp := lca_proper_of_incomp hz (distinct_leaves_incomp hx hy hxy)
  have hb : T.Branch z := ⟨x,y,hp.1,hp.2,hz⟩
  have he := noF2_nested_branches T hf hw hb (hz.2.2 w hwx hwy)
  simpa [he] using hz

-- Exactly two leaf chains cover the descendants of a nonroot branch.
theorem III1_inner_cover (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    {w : Fin T.n} (hw0 : w ≠ T.root) (hw : T.Branch w) :
    ∃ x y, T.Leaf x ∧ T.Leaf y ∧ x ≠ y ∧ IsLCA T w x y ∧
      ∀ v, Ancestor T w v → Ancestor T v x ∨ Ancestor T v y := by
  obtain ⟨a,b,ha,hb,hab⟩ := hw
  obtain ⟨x,hx,hax⟩ := T.leaf_above a
  obtain ⟨y,hy,hby⟩ := T.leaf_above b
  have hxb := lca_extend_left hab ha hax
  have hwx := T.ancestor_trans hab.1 hax
  have hwy := T.ancestor_trans hab.2.1 hby
  have hnx : w ≠ x := by
    intro e
    have h : Ancestor T a w := by simpa [← e] using hax
    exact ha (T.ancestor_antisymm hab.1 h)
  have hny : w ≠ y := by
    intro e
    have h : Ancestor T b w := by simpa [← e] using hby
    exact hb (T.ancestor_antisymm hab.2.1 h)
  have hxy := lca_extend_right hxb hb hby
  have hnxy := incomp_ne (proper_lca_incomp hxy hnx hny)
  refine ⟨x,y,hx,hy,hnxy,hxy,?_⟩
  intro v hwv
  obtain ⟨z,hz,hvz⟩ := T.leaf_above v
  by_cases hzx : z = x
  · left; simpa [hzx] using hvz
  by_cases hzy : z = y
  · right; simpa [hzy] using hvz
  have hwz := T.ancestor_trans hwv hvz
  have hxz := III1_inner_lca T hf hw0 hx hz (Ne.symm hzx) hwx hwz
  have hyz := III1_inner_lca T hf hw0 hy hz (Ne.symm hzy) hwy hwz
  have hnz := (lca_proper_of_incomp hxz (distinct_leaves_incomp hx hz (Ne.symm hzx))).2
  exact False.elim (hs (star_of_three_branches T w x y z hnx hny hnz hxy hxz hyz))

-- An embedding of Q supplies a nonroot fork with an outside vertex.
theorem Q_branch_witness (T : RootedTree) (hq : Embeds Shape.q.tree T) :
    ∃ w x, w ≠ T.root ∧ T.Branch w ∧ T.Incomp w x := by
  obtain ⟨f,hi,hfl⟩ := hq
  let r : Fin Shape.q.size := ⟨0,by decide⟩
  let s : Fin Shape.q.size := ⟨1,by decide⟩
  let w : Fin Shape.q.size := ⟨2,by decide⟩
  let u : Fin Shape.q.size := ⟨3,by decide⟩
  let v : Fin Shape.q.size := ⟨4,by decide⟩
  have hsw : IsLCA Shape.q.tree r s w := by
    apply (Shape.lca_iff _ _ _ _).mpr
    refine ⟨?_,?_,?_⟩
    · simp [r,s,w,Shape.rel]
    · simp [r,s,w,Shape.rel]
    · intro z hz1 hz2
      simp only [r,s,w,Shape.rel] at hz1 hz2 ⊢
      omega
  have huv : IsLCA Shape.q.tree w u v := by
    apply (Shape.lca_iff _ _ _ _).mpr
    refine ⟨?_,?_,?_⟩
    · simp [w,u,v,Shape.rel]
    · simp [w,u,v,Shape.rel]
    · intro z hz1 hz2
      simp only [w,u,v,Shape.rel] at hz1 hz2 ⊢
      omega
  have hrw : f r ≠ f w := fun e => (by decide : r ≠ w) (hi e)
  have hrs : f r ≠ f s := fun e => (by decide : r ≠ s) (hi e)
  have hfw : f w ≠ T.root := by
    intro he
    have h : Ancestor T (f r) (f w) := (hfl r s w hsw).2.1
    have h' : Ancestor T (f w) (f r) := by rw [he]; exact T.root_ancestor _
    exact hrw (T.ancestor_antisymm h h')
  exact ⟨f w,f s,hfw,
    ⟨f u,f v,fun e => (by decide : w ≠ u) (hi e),fun e => (by decide : w ≠ v) (hi e),hfl w u v huv⟩,
    incomp_symm (proper_lca_incomp (hfl r s w hsw) hrs hrw)⟩

-- A complete structural cover, with two leaves below w and one outside.
-- What remains is the rank-based isomorphism from this cover to Double.tree.
theorem III1_double_cover (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hf : ¬ Embeds (Shape.fork 2 1 1).tree T)
    (hd : ¬ Embeds (Double.tree 1 1 2) T) (hq : Embeds Shape.q.tree T) :
    ∃ w x y z, w ≠ T.root ∧ T.Incomp w z ∧ T.Leaf z ∧
      T.Leaf x ∧ T.Leaf y ∧ x ≠ y ∧ IsLCA T w x y ∧
      (∀ v, Ancestor T v w → v = T.root ∨ v = w) ∧
      (∀ v, v = z ∨ Ancestor T v x ∨ Ancestor T v y) := by
  obtain ⟨w,z,hw0,hw,hz⟩ := Q_branch_witness T hq
  obtain ⟨x,y,hx,hy,hxy,hl,hcov⟩ := III1_inner_cover T hs hf hw0 hw
  refine ⟨w,x,y,z,hw0,hz,III1_outside_leaf T hf hd hw hz,hx,hy,hxy,hl,
    noF2_branch_ancestors T hf hw,?_⟩
  intro v
  rcases III1_cover T hf hw v with hr|hv|hi
  · right; left; rw [hr]; exact T.root_ancestor _
  · exact Or.inr (hcov v hv)
  · exact Or.inl (III1_outside_unique T hs hf hd hw hi hz)

end WeakTree3.RootedTree
