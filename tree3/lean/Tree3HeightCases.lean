import Tree3HeightEmbed
import Tree3Profiles

/-! Height-two canonical-shape avoidance criteria. -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
namespace WeakTree3.RootedTree

theorem canonP4_1_height2 : ∀ v,
    canonP4_1.parent (canonP4_1.parent v) = canonP4_1.root := by decide
theorem canonP4_2_height2 : ∀ v,
    canonP4_2.parent (canonP4_2.parent v) = canonP4_2.root := by decide
theorem canonP4_3_height2 : ∀ v,
    canonP4_3.parent (canonP4_3.parent v) = canonP4_3.root := by decide
theorem canonP4_4_height2 : ∀ v,
    canonP4_4.parent (canonP4_4.parent v) = canonP4_4.root := by decide
theorem canonP4_5_height2 : ∀ v,
    canonP4_5.parent (canonP4_5.parent v) = canonP4_5.root := by decide

theorem canonP4_1_children_le : ∀ u : Fin canonP4_1.n,
    (canonP4_1.children u).card ≤ 3 := by decide
theorem canonP4_2_children_le : ∀ u : Fin canonP4_2.n,
    (canonP4_2.children u).card ≤ 2 := by decide
theorem canonP4_3_children_le : ∀ u : Fin canonP4_3.n,
    u ∈ canonP4_3.children canonP4_3.root → (canonP4_3.children u).card ≤ 1 := by decide
theorem canonP4_4_children_le : ∀ u : Fin canonP4_4.n,
    u ∈ canonP4_4.children canonP4_4.root → (canonP4_4.children u).card ≤ 1 := by decide

theorem degCount_canonP4_1 (k : Nat) :
    canonP4_1.degCount k = if k ≤ 3 then 1 else 0 := by
  unfold degCount
  by_cases hk : k ≤ 3
  · rw [if_pos hk]
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk3 with rfl|rfl|rfl|rfl <;> decide
  · rw [if_neg hk]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have h := canonP4_1_children_le u
    have hu' := Finset.mem_filter.mp hu
    omega

theorem embeds_canonP4_1_of_deg {T : RootedTree}
    (h2 : ∀ v, T.parent (T.parent v) = T.root)
    {u : Fin T.n} (hu : u ∈ T.children T.root) (hdeg : 3 ≤ (T.children u).card) :
    Embeds canonP4_1 T := by
  apply embeds_of_threshold (S := canonP4_1) canonP4_1_height2
  intro k
  rw [degCount_canonP4_1]
  by_cases hk : k ≤ 3
  · rw [if_pos hk]
    have hmem : u ∈ (T.children T.root).filter (fun v => k ≤ (T.children v).card) :=
      Finset.mem_filter.mpr ⟨hu, by omega⟩
    have hpos : 0 < T.degCount k := Finset.card_pos.mpr ⟨u, hmem⟩
    exact Nat.succ_le_of_lt hpos
  · rw [if_neg hk]
    exact Nat.zero_le _

theorem noP4_1_childDeg_le2 {T : RootedTree}
    (h2 : ∀ v, T.parent (T.parent v) = T.root)
    (hno : ¬ Embeds canonP4_1 T) {u : Fin T.n} (hu : u ∈ T.children T.root) :
    (T.children u).card ≤ 2 := by
  by_contra h
  exact hno (embeds_canonP4_1_of_deg h2 hu (by omega))

theorem degCount_canonP4_2 (k : Nat) :
    canonP4_2.degCount k = if k = 0 then 2 else if k ≤ 2 then 1 else 0 := by
  unfold degCount
  by_cases h0 : k = 0
  · subst k
    decide
  · by_cases hk : k ≤ 2
    · rw [if_neg h0, if_pos hk]
      have hk2 : k = 1 ∨ k = 2 := by omega
      rcases hk2 with rfl|rfl <;> decide
    · rw [if_neg h0, if_neg hk]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h := canonP4_2_children_le u
      have hu' := Finset.mem_filter.mp hu
      omega

theorem embeds_canonP4_2_of_profile {T : RootedTree}
    (h2 : ∀ v, T.parent (T.parent v) = T.root)
    (hcard : 2 ≤ T.degCount 0) {u : Fin T.n} (hu : u ∈ T.children T.root)
    (hdeg : 2 ≤ (T.children u).card) : Embeds canonP4_2 T := by
  apply embeds_of_threshold (S := canonP4_2) canonP4_2_height2
  intro k
  rw [degCount_canonP4_2]
  by_cases h0 : k = 0
  · subst k
    rw [if_pos rfl]
    exact hcard
  · by_cases hk : k ≤ 2
    · rw [if_neg h0, if_pos hk]
      have hmem : u ∈ (T.children T.root).filter (fun v => k ≤ (T.children v).card) :=
        Finset.mem_filter.mpr ⟨hu, by omega⟩
      have hpos : 0 < T.degCount k := Finset.card_pos.mpr ⟨u, hmem⟩
      exact Nat.succ_le_of_lt hpos
    · rw [if_neg h0, if_neg hk]
      exact Nat.zero_le _

theorem noP4_2_profile {T : RootedTree}
    (h2 : ∀ v, T.parent (T.parent v) = T.root)
    (hno : ¬ Embeds canonP4_2 T) :
    T.degCount 0 ≤ 1 ∨ ∀ u ∈ T.children T.root, (T.children u).card ≤ 1 := by
  by_cases hc : T.degCount 0 ≤ 1
  · exact Or.inl hc
  · right
    intro u hu
    by_contra h
    have hdeg : 2 ≤ (T.children u).card := by omega
    exact hno (embeds_canonP4_2_of_profile h2 (by omega) hu hdeg)

theorem degCount_canonP4_3 (k : Nat) :
    canonP4_3.degCount k = if k = 0 then 2 else if k = 1 then 2 else 0 := by
  unfold degCount
  by_cases h0 : k = 0
  · subst k
    decide
  · by_cases h1 : k = 1
    · subst k
      decide
    · rw [if_neg h0, if_neg h1]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h := canonP4_3_children_le u (Finset.mem_filter.mp hu).1
      have hu' := Finset.mem_filter.mp hu
      omega

theorem embeds_canonP4_3_of_profile {T : RootedTree}
    (h2 : ∀ v, T.parent (T.parent v) = T.root)
    (h0 : 2 ≤ T.degCount 0) (h1 : 2 ≤ T.degCount 1) : Embeds canonP4_3 T := by
  apply embeds_of_threshold (S := canonP4_3) canonP4_3_height2
  intro k
  rw [degCount_canonP4_3]
  by_cases hk0 : k = 0
  · subst k; rw [if_pos rfl]; exact h0
  · by_cases hk1 : k = 1
    · subst k; rw [if_neg hk0, if_pos rfl]; exact h1
    · rw [if_neg hk0, if_neg hk1]; exact Nat.zero_le _

theorem degCount_zero (T : RootedTree) : T.degCount 0 = (T.children T.root).card := by
  unfold degCount
  congr 1
  ext u
  simp

theorem noP4_3_nonleaf_le_one {T : RootedTree}
    (h2 : ∀ v, T.parent (T.parent v) = T.root)
    (hno : ¬ Embeds canonP4_3 T) : T.degCount 1 ≤ 1 := by
  by_contra h
  exact hno (embeds_canonP4_3_of_profile h2 (by
    rw [degCount_zero]
    unfold degCount at h
    have hsub : (T.children T.root).filter (fun v => 1 ≤ (T.children v).card) ⊆
        T.children T.root := Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    omega) (by omega))

theorem degCount_canonP4_4 (k : Nat) :
    canonP4_4.degCount k = if k = 0 then 3 else if k = 1 then 1 else 0 := by
  unfold degCount
  by_cases h0 : k = 0
  · subst k
    decide
  · by_cases h1 : k = 1
    · subst k
      decide
    · rw [if_neg h0, if_neg h1]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h := canonP4_4_children_le u (Finset.mem_filter.mp hu).1
      have hu' := Finset.mem_filter.mp hu
      omega

theorem embeds_canonP4_4_of_profile {T : RootedTree}
    (h2 : ∀ v, T.parent (T.parent v) = T.root)
    (h0 : 3 ≤ T.degCount 0) (h1 : 1 ≤ T.degCount 1) : Embeds canonP4_4 T := by
  apply embeds_of_threshold (S := canonP4_4) canonP4_4_height2
  intro k
  rw [degCount_canonP4_4]
  by_cases hk0 : k = 0
  · subst k; rw [if_pos rfl]; exact h0
  · by_cases hk1 : k = 1
    · subst k; rw [if_neg hk0, if_pos rfl]; exact h1
    · rw [if_neg hk0, if_neg hk1]; exact Nat.zero_le _

theorem noP4_4_profile {T : RootedTree}
    (h2 : ∀ v, T.parent (T.parent v) = T.root)
    (hno : ¬ Embeds canonP4_4 T) :
    T.degCount 0 ≤ 2 ∨ T.degCount 1 = 0 := by
  by_contra h
  push_neg at h
  exact hno (embeds_canonP4_4_of_profile h2 (by omega) (by omega))

end WeakTree3.RootedTree
