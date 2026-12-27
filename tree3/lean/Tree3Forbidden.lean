import Tree3ForkSimulation

/-! Forbidden-prefix structural lemmas, using the existing LCA model.
Candidate source: requires a local Lean/Mathlib build. -/
namespace WeakTree3
namespace RootedTree

abbrev Incomp (T : RootedTree) (x y : Fin T.n) : Prop :=
  ¬ Ancestor T x y ∧ ¬ Ancestor T y x

theorem incomp_symm {T : RootedTree} {x y : Fin T.n} (h : T.Incomp x y) : T.Incomp y x :=
  ⟨h.2,h.1⟩

theorem incomp_ne {T : RootedTree} {x y : Fin T.n} (h : T.Incomp x y) : x ≠ y := by
  intro he; subst y; exact h.1 (T.ancestor_refl x)

theorem lca_symm {T : RootedTree} {w x y : Fin T.n} (h : IsLCA T w x y) : IsLCA T w y x :=
  ⟨h.2.1,h.1,fun a ha hb => h.2.2 a hb ha⟩

theorem proper_lca_incomp {T : RootedTree} {w x y : Fin T.n}
    (h : IsLCA T w x y) (hx : w ≠ x) (hy : w ≠ y) : T.Incomp x y := by
  constructor
  · intro hxy; exact hx (T.lca_unique h (T.lca_self hxy))
  · intro hyx; exact hy (T.lca_unique h (lca_symm (T.lca_self hyx)))

theorem lca_proper_of_incomp {T : RootedTree} {w x y : Fin T.n}
    (h : IsLCA T w x y) (hn : T.Incomp x y) : w ≠ x ∧ w ≠ y := by
  constructor
  · intro he
    subst w
    exact hn.1 h.2.1
  · intro he
    subst w
    exact hn.2 h.1

-- If w is the LCA of x and z, and x' is below x, it is still the LCA
-- of x' and z, provided x is strictly below w. This is the branch lemma.
theorem lca_extend_left {T : RootedTree} {w x z x' : Fin T.n}
    (hl : IsLCA T w x z) (hx : w ≠ x) (hd : Ancestor T x x') :
    IsLCA T w x' z := by
  refine ⟨T.ancestor_trans hl.1 hd,hl.2.1,?_⟩
  intro u hu hz
  rcases T.common_ancestors_comparable hu hd with hux | hxu
  · exact hl.2.2 u hux hz
  · have hxz := T.ancestor_trans hxu hz
    have hxw := hl.2.2 x (T.ancestor_refl x) hxz
    exact False.elim (hx (T.ancestor_antisymm hl.1 hxw))

theorem lca_extend_right {T : RootedTree} {w x z z' : Fin T.n}
    (hl : IsLCA T w x z) (hz : w ≠ z) (hd : Ancestor T z z') :
    IsLCA T w x z' :=
  lca_symm (lca_extend_left (lca_symm hl) hz hd)

-- Preservation of the order plus the LCA of each incomparable pair
-- is sufficient. Comparable pairs have one endpoint as their LCA.
theorem embeds_of_order_and_incomp {S T : RootedTree} (f : Fin S.n → Fin T.n)
    (hi : Function.Injective f)
    (ha : ∀ x y, Ancestor S x y → Ancestor T (f x) (f y))
    (hb : ∀ w x y, IsLCA S w x y → S.Incomp x y → IsLCA T (f w) (f x) (f y)) :
    Embeds S T := by
  refine ⟨f,hi,?_⟩
  intro w x y hl
  by_cases hxy : Ancestor S x y
  · have he := S.lca_unique hl (S.lca_self hxy)
    subst w; exact T.lca_self (ha x y hxy)
  by_cases hyx : Ancestor S y x
  · have he := S.lca_unique hl (lca_symm (S.lca_self hyx))
    subst w; exact lca_symm (T.lca_self (ha y x hyx))
  · exact hb w x y hl ⟨hxy,hyx⟩

-- The following two small source-tree maps have only four/five vertices.
-- `fin_cases` checks all index cases, but the target tree is arbitrary.
theorem star_of_three_branches (T : RootedTree) (w x y z : Fin T.n)
    (hx : w ≠ x) (hy : w ≠ y) (hz : w ≠ z)
    (hxy : IsLCA T w x y) (hxz : IsLCA T w x z) (hyz : IsLCA T w y z) :
    Embeds Shape.star3.tree T := by
  have nxy := incomp_ne (proper_lca_incomp hxy hx hy)
  have nxz := incomp_ne (proper_lca_incomp hxz hx hz)
  have nyz := incomp_ne (proper_lca_incomp hyz hy hz)
  let f : Fin Shape.star3.size → Fin T.n := (fun i => (if i.val = 0 then w else (if i.val = 1 then x else (if i.val = 2 then y else z))))
  have hf : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [f,Shape.size,ne_comm]
  apply embeds_of_order_and_incomp f hf
  · intro i j hij
    have hh := (Shape.star3.ancestor_iff i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp_all [f,T.ancestor_refl,hxy.1,hxy.2.1,hxz.2.1]
  · intro p i j hl hn
    have hi := (Shape.star3.lca_iff p i j).mp hl
    have hni := hn.1; have hnj := hn.2
    rw [Shape.ancestor_iff] at hni hnj
    fin_cases p <;> fin_cases i <;> fin_cases j <;>
      simp [Shape.rel] at hi hni hnj <;>
      simp_all [f,hxy,hxz,hyz,lca_symm hxy,lca_symm hxz,lca_symm hyz]

-- Q: root w, side leaf x, inner branch z with leaves y and v.
theorem q_of_nested_branches (T : RootedTree) (w x z y v : Fin T.n)
    (hwx : w ≠ x) (hwz : w ≠ z) (hzy : z ≠ y) (hzv : z ≠ v)
    (hxz : IsLCA T w x z) (hyv : IsLCA T z y v) : Embeds Shape.q.tree T := by
  have hxy := lca_extend_right hxz hwz hyv.1
  have hxv := lca_extend_right hxz hwz hyv.2.1
  have hwy : w ≠ y := by
    intro e
    have hz : Ancestor T z w := by simpa only [e] using hyv.1
    exact hwz (T.ancestor_antisymm hxz.2.1 hz)
  have hwv : w ≠ v := by
    intro e
    have hz : Ancestor T z w := by simpa only [e] using hyv.2.1
    exact hwz (T.ancestor_antisymm hxz.2.1 hz)
  have nxz := incomp_ne (proper_lca_incomp hxz hwx hwz)
  have nxy := incomp_ne (proper_lca_incomp hxy hwx hwy)
  have nxv := incomp_ne (proper_lca_incomp hxv hwx hwv)
  have nyv := incomp_ne (proper_lca_incomp hyv hzy hzv)
  have hway := T.ancestor_trans hxz.2.1 hyv.1
  have hwav := T.ancestor_trans hxz.2.1 hyv.2.1
  let f : Fin Shape.q.size → Fin T.n := (fun i => (if i.val = 0 then w else (if i.val = 1 then x else (if i.val = 2 then z else (if i.val = 3 then y else v)))))
  have hf : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [f,Shape.size,ne_comm]
  apply embeds_of_order_and_incomp f hf
  · intro i j hij
    have hh := (Shape.q.ancestor_iff i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp_all [f,T.ancestor_refl,hxz.1,hxz.2.1,hyv.1,hyv.2.1,hway,hwav]
  · intro p i j hl hn
    have hi := (Shape.q.lca_iff p i j).mp hl
    have hni := hn.1; have hnj := hn.2
    rw [Shape.ancestor_iff] at hni hnj
    -- Explicitly use maximality at the inner branch (index 2).
    have hm := hi.2.2 ⟨2,by decide⟩
    fin_cases p <;> fin_cases i <;> fin_cases j <;>
      simp [Shape.rel] at hi hni hnj hm <;>
      simp_all [f,hxz,hxy,hxv,hyv,lca_symm hxz,lca_symm hxy,lca_symm hxv,lca_symm hyv]

-- Three incomparable vertices yield either a star or Q. It is enough
-- to compare two LCAs sharing one endpoint. If their values differ,
-- the deeper pair gives the inner fork of Q.
theorem forbidden_of_antichain3 (T : RootedTree) (x y z : Fin T.n)
    (hxy : T.Incomp x y) (hxz : T.Incomp x z) (hyz : T.Incomp y z) :
    Embeds Shape.star3.tree T ∨ Embeds Shape.q.tree T := by
  obtain ⟨u,hu⟩ := T.lca_exists x y
  obtain ⟨v,hv⟩ := T.lca_exists x z
  obtain ⟨r,hr⟩ := T.lca_exists y z
  have pu := lca_proper_of_incomp hu hxy
  have pv := lca_proper_of_incomp hv hxz
  have pr := lca_proper_of_incomp hr hyz
  by_cases he : u = v
  · subst v
    by_cases he' : u = r
    · subst r; exact Or.inl (star_of_three_branches T u x y z pu.1 pu.2 pv.2 hu hv hr)
    · have hur : Ancestor T u r := hr.2.2 u hu.2.1 hv.2.1
      have hxr : IsLCA T u x r := by
        refine ⟨hu.1,hur,?_⟩
        intro a hax har
        exact hu.2.2 a hax (T.ancestor_trans har hr.1)
      exact Or.inr (q_of_nested_branches T u x r y z pu.1 he' pr.1 pr.2 hxr hr)
  · rcases T.common_ancestors_comparable hu.1 hv.1 with huv | hvu
    · have hyv : IsLCA T u y v := by
        refine ⟨hu.2.1,huv,?_⟩
        intro a hay hav
        exact hu.2.2 a (T.ancestor_trans hav hv.1) hay
      exact Or.inr (q_of_nested_branches T u y v x z pu.2 he pv.1 pv.2 hyv hv)
    · have hzu : IsLCA T v z u := by
        refine ⟨hv.2.1,hvu,?_⟩
        intro a haz hau
        exact hv.2.2 a (T.ancestor_trans hau hu.1) haz
      exact Or.inr (q_of_nested_branches T v z u x y pv.2 (Ne.symm he) pu.1 pu.2 hzu hu)

-- A leaf is maximal in the ancestor order, not an extra datatype.
def Leaf (T : RootedTree) (x : Fin T.n) : Prop :=
  ∀ y, Ancestor T x y → y = x

theorem leaf_above (T : RootedTree) (x : Fin T.n) : ∃ y, T.Leaf y ∧ Ancestor T x y := by
  classical
  let S : Finset (Fin T.n) := Finset.univ.filter (fun y => Ancestor T x y)
  have hS : S.Nonempty := ⟨x,by simp [S,T.ancestor_refl]⟩
  let y := S.max' hS
  have hym : y ∈ S := Finset.max'_mem S hS
  have hxy : Ancestor T x y := by simpa [S] using hym
  refine ⟨y,?_,hxy⟩
  intro z hyz
  have hzm : z ∈ S := by simp [S,T.ancestor_trans hxy hyz]
  have hzle := Finset.le_max' S z hzm
  exact Fin.ext (Nat.le_antisymm (show z.val ≤ y.val from hzle) (T.ancestor_le hyz))

theorem distinct_leaves_incomp {T : RootedTree} {x y : Fin T.n}
    (hx : T.Leaf x) (hy : T.Leaf y) (hne : x ≠ y) : T.Incomp x y :=
  ⟨fun h => hne (hx y h).symm,fun h => hne (hy x h)⟩

-- A genuine structural theorem for arbitrary trees, not a finite search:
-- the two forbidden embeddings force every vertex onto at most two
-- root-to-leaf chains.
theorem one_or_two_leaf_cover (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) (hq : ¬ Embeds Shape.q.tree T) :
    (∃ x, T.Leaf x ∧ ∀ u, Ancestor T u x) ∨
    (∃ x y, T.Leaf x ∧ T.Leaf y ∧ x ≠ y ∧ ∀ u, Ancestor T u x ∨ Ancestor T u y) := by
  classical
  obtain ⟨x,hx,_⟩ := T.leaf_above T.root
  by_cases hall : ∀ y, T.Leaf y → y = x
  · left; refine ⟨x,hx,?_⟩
    intro u
    obtain ⟨v,hv,huv⟩ := T.leaf_above u
    simpa [hall v hv] using huv
  · push_neg at hall
    obtain ⟨y,hy,hyx⟩ := hall
    right; refine ⟨x,y,hx,hy,Ne.symm hyx,?_⟩
    intro u
    obtain ⟨z,hz,huz⟩ := T.leaf_above u
    by_cases hzx : z = x
    · left; simpa [hzx] using huz
    by_cases hzy : z = y
    · right; simpa [hzy] using huz
    rcases forbidden_of_antichain3 T x y z
      (distinct_leaves_incomp hx hy (Ne.symm hyx))
      (distinct_leaves_incomp hx hz (Ne.symm hzx))
      (distinct_leaves_incomp hy hz (Ne.symm hzy)) with h | h
    · exact False.elim (hs h)
    · exact False.elim (hq h)

end RootedTree
end WeakTree3
