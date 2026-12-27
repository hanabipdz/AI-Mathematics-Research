import Tree3Lower

/-!
General rooted-tree infrastructure for the upper-bound classification.
All statements concern the original parent-numbered tree and its LCA
embedding relation, not an alternative definition of weak tree(3).
-/
namespace WeakTree3
namespace RootedTree

def root (T : RootedTree) : Fin T.n := ⟨0,T.nonempty⟩

theorem parent_root (T : RootedTree) : T.parent T.root = T.root :=
  T.root_fixed T.root rfl

theorem parent_le (T : RootedTree) (v : Fin T.n) : (T.parent v).val ≤ v.val := by
  by_cases hv : v.val = 0
  · rw [T.root_fixed v hv]
  · exact Nat.le_of_lt (T.decreases v hv)

theorem iterate_le (T : RootedTree) (k : Nat) (v : Fin T.n) :
    (((T.parent^[k]) v).val) ≤ v.val := by
  induction k generalizing v with
  | zero => exact le_rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact le_trans (ih (T.parent v)) (T.parent_le v)

theorem iterate_root (T : RootedTree) (k : Nat) : (T.parent^[k]) T.root = T.root := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,T.parent_root,ih]

theorem iterate_root_of_le (T : RootedTree) (k : Nat) (v : Fin T.n)
    (hk : v.val ≤ k) : (T.parent^[k]) v = T.root := by
  induction k generalizing v with
  | zero =>
      have hv : v = T.root := Fin.ext (by change v.val = 0; omega)
      subst v
      rfl
  | succ k ih =>
      by_cases hv : v.val = 0
      · have he : v = T.root := Fin.ext hv
        subst v
        exact T.iterate_root (k+1)
      · rw [Function.iterate_succ_apply]
        apply ih
        have hd := T.decreases v hv
        omega

-- Any witness can be truncated at n: after at most v.val parent steps
-- the root is fixed. This makes the bounded and unbounded definitions agree.
theorem ancestor_of_iterate (T : RootedTree) (u v : Fin T.n) (k : Nat)
    (hk : (T.parent^[k]) v = u) : Ancestor T u v := by
  by_cases h : k ≤ T.n
  · exact ⟨k,h,hk⟩
  · have hv := v.isLt
    have h₁ : (T.parent^[k]) v = T.root := T.iterate_root_of_le k v (by omega)
    have h₂ : (T.parent^[T.n]) v = T.root := T.iterate_root_of_le T.n v (by omega)
    exact ⟨T.n,le_rfl,h₂.trans (h₁.symm.trans hk)⟩

theorem ancestor_refl (T : RootedTree) (v : Fin T.n) : Ancestor T v v :=
  ⟨0,Nat.zero_le _,rfl⟩

theorem root_ancestor (T : RootedTree) (v : Fin T.n) : Ancestor T T.root v :=
  ⟨T.n,Nat.le_refl _,T.iterate_root_of_le T.n v (Nat.le_of_lt v.isLt)⟩

theorem ancestor_le (T : RootedTree) {u v : Fin T.n} (h : Ancestor T u v) : u.val ≤ v.val := by
  obtain ⟨k,_,hk⟩ := h
  have hl := T.iterate_le k v
  rwa [hk] at hl

theorem ancestor_antisymm (T : RootedTree) {u v : Fin T.n}
    (h₁ : Ancestor T u v) (h₂ : Ancestor T v u) : u = v :=
  Fin.ext (Nat.le_antisymm (T.ancestor_le h₁) (T.ancestor_le h₂))

theorem ancestor_trans (T : RootedTree) {u v w : Fin T.n}
    (h₁ : Ancestor T u v) (h₂ : Ancestor T v w) : Ancestor T u w := by
  obtain ⟨k,_,hk⟩ := h₁
  obtain ⟨l,_,hl⟩ := h₂
  apply T.ancestor_of_iterate u w (k+l)
  rw [Function.iterate_add_apply,hl,hk]

theorem common_ancestors_comparable (T : RootedTree) {a b v : Fin T.n}
    (ha : Ancestor T a v) (hb : Ancestor T b v) :
    Ancestor T a b ∨ Ancestor T b a := by
  obtain ⟨k,_,hk⟩ := ha
  obtain ⟨l,_,hl⟩ := hb
  by_cases h : k ≤ l
  · right
    apply T.ancestor_of_iterate b a (l-k)
    rw [← hk, ← Function.iterate_add_apply]
    have he : l-k+k=l := by omega
    rwa [he]
  · left
    apply T.ancestor_of_iterate a b (k-l)
    rw [← hl, ← Function.iterate_add_apply]
    have he : k-l+l=k := by omega
    rwa [he]

theorem lca_self (T : RootedTree) {u v : Fin T.n} (h : Ancestor T u v) :
    IsLCA T u u v := ⟨T.ancestor_refl u,h,fun _ ha _ => ha⟩

theorem lca_unique (T : RootedTree) {w z u v : Fin T.n}
    (hw : IsLCA T w u v) (hz : IsLCA T z u v) : w = z :=
  T.ancestor_antisymm (hz.2.2 w hw.1 hw.2.1) (hw.2.2 z hz.1 hz.2.1)

-- Maximal vertex number among common ancestors is their LCA.
-- Comparability holds because both are on the same parent chain.
theorem lca_exists (T : RootedTree) (u v : Fin T.n) : ∃ w, IsLCA T w u v := by
  classical
  let S : Finset (Fin T.n) := Finset.univ.filter (fun a => Ancestor T a u ∧ Ancestor T a v)
  have hS : S.Nonempty := by
    refine ⟨T.root,?_⟩
    simp [S,T.root_ancestor]
  let w := S.max' hS
  have hw : w ∈ S := Finset.max'_mem S hS
  have hw' : Ancestor T w u ∧ Ancestor T w v := by
    simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and] using hw
  refine ⟨w,hw'.1,hw'.2,?_⟩
  intro a hau hav
  have ham : a ∈ S := by simp [S,hau,hav]
  have hale : a ≤ w := Finset.le_max' S a ham
  rcases T.common_ancestors_comparable hau hw'.1 with h | h
  · exact h
  · have hwa : w.val ≤ a.val := T.ancestor_le h
    have haw : a.val ≤ w.val := hale
    have he : a = w := Fin.ext (Nat.le_antisymm haw hwa)
    rw [he]
    exact T.ancestor_refl w

end RootedTree

theorem embeds_refl (T : RootedTree) : Embeds T T :=
  ⟨id,fun _ _ h => h,fun _ _ _ h => h⟩

theorem embeds_trans {S T U : RootedTree} (h₁ : Embeds S T) (h₂ : Embeds T U) : Embeds S U := by
  obtain ⟨f,hf,hfl⟩ := h₁
  obtain ⟨g,hg,hgl⟩ := h₂
  exact ⟨g ∘ f,hg.comp hf,fun w u v h => hgl (f w) (f u) (f v) (hfl w u v h)⟩

theorem embedding_ancestor_iff {S T : RootedTree} {f : Fin S.n → Fin T.n}
    (hi : Function.Injective f)
    (hf : ∀ w u v, IsLCA S w u v → IsLCA T (f w) (f u) (f v))
    (u v : Fin S.n) : Ancestor S u v ↔ Ancestor T (f u) (f v) := by
  constructor
  · intro h
    exact (hf u u v (S.lca_self h)).2.1
  · intro h
    obtain ⟨w,hw⟩ := S.lca_exists u v
    have hl := T.lca_unique (hf w u v hw) (T.lca_self h)
    have he : w = u := hi hl
    have hwu := hw.2.1
    simpa only [he] using hwu

-- Replacing one term by a supertree preserves the outgoing comparisons
-- but might create a new incoming comparison. At the FIRST position
-- there is no incoming comparison, so the operation is always safe.
def replaceFirst {len : Nat} (seq : Fin len → RootedTree) (T : RootedTree) : Fin len → RootedTree :=
  fun i => if i.val = 0 then T else seq i

theorem bad_replace_first {len : Nat} {seq : Fin len → RootedTree}
    (hbad : BadSequence seq) (hpos : 0 < len) (T : RootedTree) (hsize : T.n ≤ 4)
    (he : Embeds (seq ⟨0,hpos⟩) T) : BadSequence (replaceFirst seq T) := by
  constructor
  · intro i
    unfold replaceFirst
    split
    · omega
    · exact hbad.1 i
  · intro i j hij hh
    have hij' : i.val < j.val := hij
    have hj : j.val ≠ 0 := by omega
    by_cases hi : i.val = 0
    · have hie : i = ⟨0,hpos⟩ := Fin.ext hi
      have hcomp : Embeds T (seq j) := by simpa [replaceFirst,hi,hj] using hh
      apply hbad.2 i j hij
      rw [hie]
      exact embeds_trans he hcomp
    · exact hbad.2 i j hij (by simpa [replaceFirst,hi,hj] using hh)

end WeakTree3
