import Tree3Path3Canon
import Tree3ProofTools

/-! Embeddings of star-shaped source trees and degree bounds. -/
set_option maxHeartbeats 6000000
namespace WeakTree3.RootedTree

theorem not_mem_own_children (T : RootedTree) (w : Fin T.n) :
    w ∉ T.children w := by
  intro hw
  have hw' := (T.mem_children w w).mp hw
  by_cases hw0 : w = T.root
  · exact hw'.1 hw0
  · exact T.child_parent_ne hw0 hw'.2

theorem children_mem_parent (T : RootedTree) {u w : Fin T.n}
    (h : u ∈ T.children w) : T.parent u = w :=
  ((T.mem_children u w).mp h).2

theorem parent_eq_root_of_star (T : RootedTree)
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (hdeg1 : T.degCount 1 = 0) {v : Fin T.n} (hv : v ≠ T.root) :
    T.parent v = T.root := by
  classical
  rcases T.level_two_cover hh v with he | hc | ⟨ha, hv'⟩
  · exact False.elim (hv he)
  · exact ((T.mem_children v T.root).mp hc).2
  · have hmem : T.parent v ∈ (T.children T.root).filter
        (fun u => 1 ≤ (T.children u).card) := by
      exact Finset.mem_filter.mpr ⟨ha, Finset.card_pos.mpr ⟨v, hv'⟩⟩
    have hpos : 0 < T.degCount 1 := Finset.card_pos.mpr ⟨T.parent v, hmem⟩
    omega

theorem iterate_root_star (T : RootedTree) :
    ∀ k : Nat, (T.parent^[k]) T.root = T.root := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, T.parent_root, ih]

theorem iterate_parent_of_star (T : RootedTree)
    (hpar : ∀ v, v ≠ T.root → T.parent v = T.root)
    (v : Fin T.n) :
    ∀ k : Nat, 1 ≤ k → (T.parent^[k]) v = T.root := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply]
    by_cases hk0 : k = 0
    · subst k
      simp only [Function.iterate_zero, id_eq]
      by_cases hv : v = T.root
      · rw [hv, T.parent_root]
      · exact hpar v hv
    · have hk1 : 1 ≤ k := by omega
      by_cases hv : v = T.root
      · rw [hv, T.parent_root]
        exact T.iterate_root_star k
      · rw [hpar v hv]
        exact T.iterate_root_star k

theorem ancestor_of_star_iff (T : RootedTree)
    (hpar : ∀ v, v ≠ T.root → T.parent v = T.root)
    (u v : Fin T.n) :
    Ancestor T u v ↔ u = v ∨ u = T.root := by
  constructor
  · rintro ⟨k, hk, hku⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · left; simpa using hku.symm
    · right
      rw [T.iterate_parent_of_star hpar v k hpos] at hku
      exact hku.symm
  · intro h
    rcases h with h | h
    · subst u
      exact T.ancestor_refl _
    · subst u
      exact T.root_ancestor v

/-- A star-shaped source tree embeds into any target vertex with enough
children. -/
theorem star_source_embeds_of_children {S T : RootedTree}
    (hhS : ∀ v, S.parent (S.parent v) = S.root)
    (hstar : S.degCount 1 = 0)
    (w : Fin T.n)
    (hcard : S.degCount 0 ≤ (T.children w).card) :
    Embeds S T := by
  classical
  have hpar : ∀ v, v ≠ S.root → S.parent v = S.root :=
    fun v hv => S.parent_eq_root_of_star hhS hstar hv
  have hrootdeg : (S.children S.root).card = S.degCount 0 := by
    rw [S.degCount_zero']
  have hcard' : (S.children S.root).card ≤ (T.children w).card := by omega
  obtain ⟨φ, hφinj, _⟩ := exists_inj_threshold (S.children S.root) (T.children w)
    (fun _ => 0) (fun _ => 0) (by
      intro k
      by_cases hk : k = 0
      · subst k; simpa using hcard'
      · have hx : (S.children S.root).filter (fun x => k ≤ (0:Nat)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have := (Finset.mem_filter.mp hx).2
          omega
        have hy : (T.children w).filter (fun y => k ≤ (0:Nat)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro y hy
          have := (Finset.mem_filter.mp hy).2
          omega
        rw [hx, hy]
        simp)
  let f : Fin S.n → Fin T.n := fun v =>
    if hv : v = S.root then w
    else
      have hmem : v ∈ S.children S.root :=
        (S.mem_children v S.root).mpr ⟨hv, hpar v hv⟩
      (φ ⟨v, hmem⟩).val
  have f_root : f S.root = w := by simp [f]
  have f_child : ∀ v (hv : v ≠ S.root), f v = (φ ⟨v, (S.mem_children v S.root).mpr ⟨hv, hpar v hv⟩⟩).val := by
    intro v hv
    simp [f, hv]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x = S.root
    · subst x
      by_cases hy : y = S.root
      · exact hy.symm
      · rw [f_root, f_child y hy] at hxy
        have hmem := (φ ⟨y, (S.mem_children y S.root).mpr ⟨hy, hpar y hy⟩⟩).property
        have hp := ((T.mem_children _ w).mp hmem).2
        have hne : (φ ⟨y, (S.mem_children y S.root).mpr ⟨hy, hpar y hy⟩⟩).val ≠ w := by
          intro he
          apply T.not_mem_own_children w
          rw [he] at hmem
          exact hmem
        exact False.elim (hne hxy.symm)
    · by_cases hy : y = S.root
      · subst y
        rw [f_root, f_child x hx] at hxy
        have hmem := (φ ⟨x, (S.mem_children x S.root).mpr ⟨hx, hpar x hx⟩⟩).property
        have hne : (φ ⟨x, (S.mem_children x S.root).mpr ⟨hx, hpar x hx⟩⟩).val ≠ w := by
          intro he
          apply T.not_mem_own_children w
          rw [he] at hmem
          exact hmem
        exact False.elim (hne hxy)
      · rw [f_child x hx, f_child y hy] at hxy
        have hsub := hφinj (Subtype.ext hxy)
        exact congrArg Subtype.val hsub
  have hchildren : ∀ v (hv : v ≠ S.root), f v ∈ T.children w := by
    intro v hv
    rw [f_child v hv]
    exact (φ ⟨v, (S.mem_children v S.root).mpr ⟨hv, hpar v hv⟩⟩).property
  have hancS : ∀ u v, Ancestor S u v ↔ u = v ∨ u = S.root :=
    S.ancestor_of_star_iff hpar
  apply embeds_of_order_and_incomp f hf_inj
  · intro x y hxy
    have hxy' := (hancS x y).mp hxy
    rcases hxy' with rfl | hxroot
    · exact T.ancestor_refl _
    · rw [hxroot, f_root]
      by_cases hy : y = S.root
      · rw [hy, f_root]; exact T.ancestor_refl _
      · have hpT : T.parent (f y) = w := ((T.mem_children _ _).mp (hchildren y hy)).2
        have hanc := T.parent_ancestor (f y)
        rwa [hpT] at hanc
  · intro p x y hl hn
    have hxroot : x ≠ S.root := by
      intro he; subst x; exact hn.1 (S.root_ancestor y)
    have hyroot : y ≠ S.root := by
      intro he; subst y; exact hn.2 (S.root_ancestor x)
    have hpx : S.parent x = S.root := hpar x hxroot
    have hpy : S.parent y = S.root := hpar y hyroot
    have hxyne : x ≠ y := incomp_ne hn
    have hlroot : IsLCA S S.root x y := by
      have := S.siblings_lca (hpx.trans hpy.symm) hxyne
      simpa [hpx, hpy] using this
    have hp : p = S.root := S.lca_unique hl hlroot
    subst p
    have hneT : f x ≠ f y := fun he => hxyne (hf_inj he)
    have hmemx := hchildren x hxroot
    have hmemy := hchildren y hyroot
    have hpxT : T.parent (f x) = w := ((T.mem_children _ _).mp hmemx).2
    have hpyT : T.parent (f y) = w := ((T.mem_children _ _).mp hmemy).2
    have htl := T.siblings_lca (hpxT.trans hpyT.symm) hneT
    rw [hpxT] at htl
    rw [f_root]
    exact htl

end WeakTree3.RootedTree
