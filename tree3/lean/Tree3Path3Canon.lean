import Tree3Path3Setup

/-! Degree profiles of the five canonical size-five P4-free trees. -/
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
namespace WeakTree3
namespace Path3Case
open WeakTree3.RootedTree

theorem canonA_height2 : ∀ v, canonA.parent (canonA.parent v) = canonA.root := by
  intro v; fin_cases v <;> decide
theorem canonB_height2 : ∀ v, canonB.parent (canonB.parent v) = canonB.root := by
  intro v; fin_cases v <;> decide
theorem canonC_height2 : ∀ v, canonC.parent (canonC.parent v) = canonC.root := by
  intro v; fin_cases v <;> decide
theorem canonD_height2 : ∀ v, canonD.parent (canonD.parent v) = canonD.root := by
  intro v; fin_cases v <;> decide
theorem canonE_height2 : ∀ v, canonE.parent (canonE.parent v) = canonE.root := by
  intro v; fin_cases v <;> decide

theorem canonA_deg0 : canonA.degCount 0 = 4 := by
  unfold RootedTree.degCount; decide
theorem canonB_deg0 : canonB.degCount 0 = 3 := by
  unfold RootedTree.degCount; decide
theorem canonB_deg1 : canonB.degCount 1 = 1 := by
  unfold RootedTree.degCount; decide
theorem canonC_deg0 : canonC.degCount 0 = 2 := by
  unfold RootedTree.degCount; decide
theorem canonC_deg1 : canonC.degCount 1 = 2 := by
  unfold RootedTree.degCount; decide
theorem canonD_deg0 : canonD.degCount 0 = 2 := by
  unfold RootedTree.degCount; decide
theorem canonD_deg1 : canonD.degCount 1 = 1 := by
  unfold RootedTree.degCount; decide
theorem canonD_deg2 : canonD.degCount 2 = 1 := by
  unfold RootedTree.degCount; decide
theorem canonE_deg0 : canonE.degCount 0 = 1 := by
  unfold RootedTree.degCount; decide
theorem canonE_deg1 : canonE.degCount 1 = 1 := by
  unfold RootedTree.degCount; decide
theorem canonE_deg2 : canonE.degCount 2 = 1 := by
  unfold RootedTree.degCount; decide
theorem canonE_deg3 : canonE.degCount 3 = 1 := by
  unfold RootedTree.degCount; decide

theorem canonA_deg_zero (k : Nat) (hk : 1 ≤ k) : canonA.degCount k = 0 := by
  apply RootedTree.degCount_eq_zero_of_children_lt
  intro u hu
  have hle : ∀ u : Fin canonA.n, u ∈ canonA.children canonA.root →
      (canonA.children u).card ≤ 0 := by decide
  have := hle u hu
  omega

theorem canonB_deg_zero (k : Nat) (hk : 2 ≤ k) : canonB.degCount k = 0 := by
  apply RootedTree.degCount_eq_zero_of_children_lt
  intro u hu
  have hle : ∀ u : Fin canonB.n, u ∈ canonB.children canonB.root →
      (canonB.children u).card ≤ 1 := by decide
  have := hle u hu
  omega

theorem canonC_deg_zero (k : Nat) (hk : 2 ≤ k) : canonC.degCount k = 0 := by
  apply RootedTree.degCount_eq_zero_of_children_lt
  intro u hu
  have hle : ∀ u : Fin canonC.n, u ∈ canonC.children canonC.root →
      (canonC.children u).card ≤ 1 := by decide
  have := hle u hu
  omega

theorem canonD_deg_zero (k : Nat) (hk : 3 ≤ k) : canonD.degCount k = 0 := by
  apply RootedTree.degCount_eq_zero_of_children_lt
  intro u hu
  have hle : ∀ u : Fin canonD.n, u ∈ canonD.children canonD.root →
      (canonD.children u).card ≤ 2 := by decide
  have := hle u hu
  omega

theorem canonE_deg_zero (k : Nat) (hk : 4 ≤ k) : canonE.degCount k = 0 := by
  apply RootedTree.degCount_eq_zero_of_children_lt
  intro u hu
  have hle : ∀ u : Fin canonE.n, u ∈ canonE.children canonE.root →
      (canonE.children u).card ≤ 3 := by decide
  have := hle u hu
  omega

theorem embeds_canonA_of_deg {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (h0 : 4 ≤ T.degCount 0) : Embeds canonA T := by
  apply RootedTree.embeds_of_threshold canonA_height2 (T := T)
  intro k
  by_cases hk : k = 0
  · subst k; rw [canonA_deg0]; exact h0
  · rw [canonA_deg_zero k (by omega)]
    exact Nat.zero_le _

theorem embeds_canonB_of_deg {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (h0 : 3 ≤ T.degCount 0) (h1 : 1 ≤ T.degCount 1) : Embeds canonB T := by
  apply RootedTree.embeds_of_threshold canonB_height2 (T := T)
  intro k
  by_cases hk0 : k = 0
  · subst k; rw [canonB_deg0]; exact h0
  · by_cases hk1 : k = 1
    · subst k; rw [canonB_deg1]; exact h1
    · rw [canonB_deg_zero k (by omega)]
      exact Nat.zero_le _

theorem embeds_canonC_of_deg {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (h0 : 2 ≤ T.degCount 0) (h1 : 2 ≤ T.degCount 1) : Embeds canonC T := by
  apply RootedTree.embeds_of_threshold canonC_height2 (T := T)
  intro k
  by_cases hk0 : k = 0
  · subst k; rw [canonC_deg0]; exact h0
  · by_cases hk1 : k = 1
    · subst k; rw [canonC_deg1]; exact h1
    · rw [canonC_deg_zero k (by omega)]
      exact Nat.zero_le _

theorem embeds_canonD_of_deg {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (h0 : 2 ≤ T.degCount 0) (h1 : 1 ≤ T.degCount 1) (h2 : 1 ≤ T.degCount 2) :
    Embeds canonD T := by
  apply RootedTree.embeds_of_threshold canonD_height2 (T := T)
  intro k
  by_cases hk0 : k = 0
  · subst k; rw [canonD_deg0]; exact h0
  · by_cases hk1 : k = 1
    · subst k; rw [canonD_deg1]; exact h1
    · by_cases hk2 : k = 2
      · subst k; rw [canonD_deg2]; exact h2
      · rw [canonD_deg_zero k (by omega)]
        exact Nat.zero_le _

theorem embeds_canonE_of_deg {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (h3 : 1 ≤ T.degCount 3) : Embeds canonE T := by
  apply RootedTree.embeds_of_threshold canonE_height2 (T := T)
  intro k
  by_cases hk : k ≤ 3
  · have hk0 : k ≤ 3 := hk
    have hanti := T.degCount_anti hk0
    have hge : 1 ≤ T.degCount k := le_trans h3 hanti
    interval_cases k <;> simp [canonE_deg0, canonE_deg1, canonE_deg2, canonE_deg3, hge]
  · rw [canonE_deg_zero k (by omega)]
    exact Nat.zero_le _

end Path3Case
end WeakTree3
