import Tree3HeightCases
import Tree3HeightTwo

/-! Threshold counts and conjugate child-degree coordinates for
height-two trees. -/
set_option maxHeartbeats 5000000
open scoped BigOperators
namespace WeakTree3.RootedTree

/-- Number of positive levels `k < T.n` at which at least `a` root
children have degree at least `k`.  For a height-two tree this is the
`a`-th largest child degree (or zero if there are fewer than `a`
children). -/
noncomputable def degreeCount (T : RootedTree) (a : Nat) : Nat :=
  ((Finset.range T.n).filter (fun k => 1 ≤ k ∧ a ≤ T.degCount k)).card

theorem degCount_zero' (T : RootedTree) :
    T.degCount 0 = (T.children T.root).card := by
  unfold degCount
  congr 1
  ext u
  simp

theorem degCount_anti (T : RootedTree) {k l : Nat} (hkl : k ≤ l) :
    T.degCount l ≤ T.degCount k := by
  classical
  unfold degCount
  apply Finset.card_le_card
  intro u hu
  have hu' := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hu'.1, le_trans hkl hu'.2⟩

theorem degCount_eq_zero_of_children_lt (T : RootedTree) {k : Nat}
    (hk : ∀ u ∈ T.children T.root, (T.children u).card < k) :
    T.degCount k = 0 := by
  classical
  unfold degCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have hu' := Finset.mem_filter.mp hu
  have := hk u hu'.1
  omega

theorem children_card_lt_n (T : RootedTree) (u : Fin T.n) :
    (T.children u).card < T.n := by
  classical
  have hsub : T.children u ⊆ Finset.univ.erase u := by
    intro v hv
    have hv' := (T.mem_children v u).mp hv
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
    intro he
    have hp := hv'.2
    rw [← he] at hp
    exact T.child_parent_ne hv'.1 hp
  have hcard := Finset.card_le_card hsub
  have hnn := T.nonempty
  rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
    Fintype.card_fin] at hcard
  omega

theorem degCount_eq_zero_of_n_le (T : RootedTree) {k : Nat} (hk : T.n ≤ k) :
    T.degCount k = 0 := by
  apply degCount_eq_zero_of_children_lt
  intro u _
  have := T.children_card_lt_n u
  omega

theorem degreeCount_le_pred (T : RootedTree) (a : Nat) :
    T.degreeCount a ≤ T.n - 1 := by
  classical
  unfold degreeCount
  have hsub : (Finset.range T.n).filter (fun k => 1 ≤ k ∧ a ≤ T.degCount k) ⊆
      Finset.Icc 1 (T.n-1) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hklt := Finset.mem_range.mp hk'.1
    exact Finset.mem_Icc.mpr ⟨hk'.2.1, by omega⟩
  have h := Finset.card_le_card hsub
  have hcard : (Finset.Icc 1 (T.n-1)).card = T.n - 1 := by
    rw [Nat.card_Icc]
    have := T.nonempty
    omega
  omega

theorem le_degCount_iff_le_degreeCount (T : RootedTree) {a k : Nat}
    (ha : 1 ≤ a) (hk : 1 ≤ k) :
    a ≤ T.degCount k ↔ k ≤ T.degreeCount a := by
  classical
  let S := (Finset.range T.n).filter (fun j => 1 ≤ j ∧ a ≤ T.degCount j)
  have hS : S = (Finset.range T.n).filter (fun j => 1 ≤ j ∧ a ≤ T.degCount j) := rfl
  have hdown : ∀ j ∈ S, ∀ i, 1 ≤ i → i ≤ j → i ∈ S := by
    intro j hj i hi1 hij
    have hj' := Finset.mem_filter.mp hj
    have hjrange := Finset.mem_range.mp hj'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨hi1, le_trans hj'.2.2 (T.degCount_anti hij)⟩⟩
  constructor
  · intro hle
    have hmem : k ∈ S := by
      have hklt : k < T.n := by
        by_contra hge
        have hT : T.n ≤ k := by omega
        have hz := T.degCount_eq_zero_of_n_le hT
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, ⟨hk, hle⟩⟩
    -- `S` contains `Icc 1 k`, so its cardinal is at least `k`.
    have hsub : Finset.Icc 1 k ⊆ S := by
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      exact hdown k hmem i hi'.1 hi'.2
    have hc := Finset.card_le_card hsub
    have hcard : (Finset.Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
    have hScard : S.card = T.degreeCount a := rfl
    omega
  · intro hle
    by_contra hlt
    have hnot : ¬ a ≤ T.degCount k := by omega
    have hklt : k < T.n := by
      have hdc := T.degreeCount_le_pred a
      omega
    -- Every element of `S` is below `k` (otherwise downward closure gives `k ∈ S`).
    have hsub : S ⊆ Finset.Icc 1 (k-1) := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjpos := hj'.2.1
      by_contra hnotmem
      have hjk : k ≤ j := by
        have hnot' : ¬ (1 ≤ j ∧ j ≤ k-1) := by
          intro hcon
          exact hnotmem (Finset.mem_Icc.mpr hcon)
        omega
      exact hnot (by
        have : k ∈ S := hdown j hj k hk hjk
        exact (Finset.mem_filter.mp this).2.2)
    have hc := Finset.card_le_card hsub
    have hcard : (Finset.Icc 1 (k-1)).card = k-1 := by rw [Nat.card_Icc]; omega
    have hScard : S.card = T.degreeCount a := rfl
    omega

theorem degreeCount_eq_max_degree_of_le_two (T : RootedTree)
    (hcard : T.degCount 0 ≤ 2) (k : Nat) (hk : 1 ≤ k) :
    T.degCount k = (if k ≤ T.degreeCount 1 then 1 else 0) +
      (if k ≤ T.degreeCount 2 then 1 else 0) := by
  classical
  have hle2 : T.degCount k ≤ 2 := le_trans (T.degCount_anti (Nat.zero_le k)) hcard
  have h1 := (T.le_degCount_iff_le_degreeCount (a := 1) (by decide) (k := k) hk).symm
  have h2 := (T.le_degCount_iff_le_degreeCount (a := 2) (by decide) (k := k) hk).symm
  by_cases c2 : k ≤ T.degreeCount 2
  · have hge2 : 2 ≤ T.degCount k := h2.mp c2
    have c1 : k ≤ T.degreeCount 1 := by
      have : 1 ≤ T.degCount k := by omega
      exact (T.le_degCount_iff_le_degreeCount (a := 1) (by decide) (k := k) hk).mp this
    simp only [c1, c2, if_true]
    omega
  · by_cases c1 : k ≤ T.degreeCount 1
    · have hge1 : 1 ≤ T.degCount k := h1.mp c1
      have hlt2 : ¬ 2 ≤ T.degCount k := fun hh => c2 (h2.mpr hh)
      simp only [c1, c2, if_true, if_false]
      omega
    · have hlt1 : ¬ 1 ≤ T.degCount k := fun hh => c1 (h1.mpr hh)
      simp only [c1, c2, if_false]
      omega

/-- If two height-two trees both have two root children and their
ordered child-degree pairs are dominated, then the first embeds into
the second (sufficient threshold matching). -/
theorem embeds_of_degreeCount_two {S T : RootedTree}
    (hS2 : S.degCount 0 = 2) (hT2 : T.degCount 0 = 2)
    (h1 : S.degreeCount 1 ≤ T.degreeCount 1)
    (h2 : S.degreeCount 2 ≤ T.degreeCount 2)
    (hhS : ∀ v, S.parent (S.parent v) = S.root) :
    Embeds S T := by
  apply embeds_of_threshold hhS
  intro k
  have hSle : S.degCount 0 ≤ 2 := by omega
  have hTle : T.degCount 0 ≤ 2 := by omega
  by_cases hk0 : k = 0
  · subst k; omega
  have hk : 1 ≤ k := by omega
  rw [S.degreeCount_eq_max_degree_of_le_two hSle k hk,
      T.degreeCount_eq_max_degree_of_le_two hTle k hk]
  have hx : (if k ≤ S.degreeCount 1 then 1 else 0) ≤
      (if k ≤ T.degreeCount 1 then 1 else 0) := by
    split_ifs <;> omega
  have hy : (if k ≤ S.degreeCount 2 then 1 else 0) ≤
      (if k ≤ T.degreeCount 2 then 1 else 0) := by
    split_ifs <;> omega
  omega


theorem degCount_eq_sum_indicator (T : RootedTree) (k : Nat) :
    T.degCount k =
      ∑ u ∈ T.children T.root, (if k ≤ (T.children u).card then 1 else 0) := by
  classical
  unfold degCount
  rw [Finset.card_filter]


theorem degreeCount_eq_sum_indicator (T : RootedTree) (a : Nat) :
    T.degreeCount a =
      ∑ k ∈ Finset.range T.n,
        (if (1 ≤ k ∧ a ≤ T.degCount k) then (1:Nat) else 0) := by
  classical
  unfold degreeCount
  rw [Finset.card_filter]

theorem degreeCount_le_sum_degCount (T : RootedTree) {a : Nat} (ha : 1 ≤ a) :
    T.degreeCount a ≤ ∑ k ∈ Finset.range T.n, T.degCount k := by
  rw [T.degreeCount_eq_sum_indicator a]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : 1 ≤ k
  · by_cases hg : a ≤ T.degCount k
    · simp only [hk, hg, and_self, if_true]
      omega
    · simp only [hk, hg, and_false, if_false]
      exact Nat.zero_le _
  · simp only [hk, false_and, if_false]
    exact Nat.zero_le _

theorem degreeCount_one_add_two_le_sum_degCount (T : RootedTree) :
    T.degreeCount 1 + T.degreeCount 2 ≤
      ∑ k ∈ Finset.range T.n, T.degCount k := by
  rw [T.degreeCount_eq_sum_indicator 1, T.degreeCount_eq_sum_indicator 2,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : 1 ≤ k
  · by_cases h1 : 1 ≤ T.degCount k
    · by_cases h2 : 2 ≤ T.degCount k
      · simp only [hk, h1, h2, and_self, if_true]
      · simp only [hk, h1, h2, and_self, and_false, if_true, if_false]
    · have h2 : ¬ 2 ≤ T.degCount k := by omega
      simp only [hk, h1, h2, and_self, and_false, if_false]
      exact Nat.zero_le _
  · simp only [hk, false_and, if_false]
    exact Nat.zero_le _

theorem sum_degCount_eq_sum_children (T : RootedTree) :
    (∑ k ∈ Finset.range T.n, T.degCount k) =
      (T.children T.root).card +
        (T.children T.root).sum (fun u => (T.children u).card) := by
  classical
  simp_rw [T.degCount_eq_sum_indicator]
  rw [Finset.sum_comm]
  have hinner : ∀ u ∈ T.children T.root,
      (∑ k ∈ Finset.range T.n, (if k ≤ (T.children u).card then (1:Nat) else 0)) =
        1 + (T.children u).card := by
    intro u _
    have hlt := T.children_card_lt_n u
    have hsum : (∑ k ∈ Finset.range T.n, (if k ≤ (T.children u).card then (1:Nat) else 0)) =
        (((Finset.range T.n).filter (fun k => k ≤ (T.children u).card)).card) := by
      rw [Finset.card_filter]
    rw [hsum]
    have hf : (Finset.range T.n).filter (fun k => k ≤ (T.children u).card) =
        Finset.range ((T.children u).card + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
    omega
  have hcongr : (∑ u ∈ T.children T.root,
      (∑ k ∈ Finset.range T.n, (if k ≤ (T.children u).card then (1:Nat) else 0))) =
      ∑ u ∈ T.children T.root, (1 + (T.children u).card) :=
    Finset.sum_congr rfl hinner
  rw [hcongr, Finset.sum_add_distrib]
  have hcard : (∑ u ∈ T.children T.root, (1:Nat)) = (T.children T.root).card := by
    simp
  rw [hcard]

theorem sum_range_eq_of_zero {f : Nat → Nat} {n m : Nat}
    (hn : ∀ k, n ≤ k → f k = 0) (hm : ∀ k, m ≤ k → f k = 0) :
    (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range m, f k := by
  rcases le_total n m with hnm | hmn
  · apply Finset.sum_subset (Finset.range_subset_range.mpr hnm)
    intro k hkm hkn
    have hkn' : n ≤ k := by
      simp only [Finset.mem_range] at hkn ⊢
      omega
    exact hn k hkn'
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr hmn)
    intro k hkn hkm
    have hkm' : m ≤ k := by
      simp only [Finset.mem_range] at hkm ⊢
      omega
    exact hm k hkm'

theorem height_two_n_eq_one_add_degCount_sum (T : RootedTree)
    (hh : ∀ v, T.parent (T.parent v) = T.root) :
    T.n = 1 + ∑ k ∈ Finset.range T.n, T.degCount k := by
  have hs := T.height_two_size hh
  have hsum := T.sum_degCount_eq_sum_children
  omega

theorem height_two_n_eq_one_add_sum_range (T : RootedTree)
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    {m : Nat} (hm : T.degCount m = 0) :
    T.n = 1 + ∑ k ∈ Finset.range m, T.degCount k := by
  have hbase := T.height_two_n_eq_one_add_degCount_sum hh
  have hsum := sum_range_eq_of_zero (f := T.degCount)
    (n := T.n) (m := m)
    (by intro k hk; exact T.degCount_eq_zero_of_n_le hk)
    (by intro k hk; have h := T.degCount_anti hk; omega)
  omega



theorem degreeCount_le_sum_children (T : RootedTree) {a : Nat} (ha : 1 ≤ a) :
    T.degreeCount a ≤ (T.children T.root).sum (fun u => (T.children u).card) := by
  classical
  have hsum := T.sum_degCount_eq_sum_children
  -- Remove the k = 0 term from the degCount sum.
  have hsplit : (∑ k ∈ Finset.range T.n, T.degCount k) =
      T.degCount 0 + ∑ j ∈ Finset.range (T.n - 1), T.degCount (j+1) := by
    have hn := T.nonempty
    have h := Finset.sum_range_succ' (f := T.degCount) (n := T.n - 1)
    have hn' : T.n - 1 + 1 = T.n := by omega
    simpa [hn', Nat.add_comm] using h
  rw [T.degreeCount_eq_sum_indicator a]
  have hsplit2 : (∑ k ∈ Finset.range T.n,
      (if (1 ≤ k ∧ a ≤ T.degCount k) then (1:Nat) else 0)) =
      ∑ j ∈ Finset.range (T.n - 1),
        (if (1 ≤ j+1 ∧ a ≤ T.degCount (j+1)) then (1:Nat) else 0) := by
    have hn := T.nonempty
    have h := Finset.sum_range_succ' (f := fun k =>
      (if (1 ≤ k ∧ a ≤ T.degCount k) then (1:Nat) else 0)) (n := T.n - 1)
    have hn' : T.n - 1 + 1 = T.n := by omega
    simpa [hn', Nat.add_comm] using h
  rw [hsplit2]
  have hle : (∑ j ∈ Finset.range (T.n - 1),
        (if (1 ≤ j+1 ∧ a ≤ T.degCount (j+1)) then (1:Nat) else 0)) ≤
      ∑ j ∈ Finset.range (T.n - 1), T.degCount (j+1) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases h : 1 ≤ j+1 ∧ a ≤ T.degCount (j+1)
    · simp only [h, if_true]
      exact le_trans ha h.2
    · simp only [h, if_false]
      exact Nat.zero_le _
  have hsum' : (∑ j ∈ Finset.range (T.n - 1), T.degCount (j+1)) =
      (T.children T.root).sum (fun u => (T.children u).card) := by
    rw [← T.degCount_zero'] at hsum
    omega
  omega

theorem degreeCount_one_add_two_le_sum_children (T : RootedTree) :
    T.degreeCount 1 + T.degreeCount 2 ≤
      (T.children T.root).sum (fun u => (T.children u).card) := by
  classical
  have hsum := T.sum_degCount_eq_sum_children
  have hsplit : (∑ k ∈ Finset.range T.n, T.degCount k) =
      T.degCount 0 + ∑ j ∈ Finset.range (T.n - 1), T.degCount (j+1) := by
    have hn := T.nonempty
    have h := Finset.sum_range_succ' (f := T.degCount) (n := T.n - 1)
    have hn' : T.n - 1 + 1 = T.n := by omega
    simpa [hn', Nat.add_comm] using h
  have hsplit2 : (∑ k ∈ Finset.range T.n,
      ((if (1 ≤ k ∧ 1 ≤ T.degCount k) then (1:Nat) else 0) +
       (if (1 ≤ k ∧ 2 ≤ T.degCount k) then (1:Nat) else 0))) =
      ∑ j ∈ Finset.range (T.n - 1),
        ((if (1 ≤ j+1 ∧ 1 ≤ T.degCount (j+1)) then (1:Nat) else 0) +
         (if (1 ≤ j+1 ∧ 2 ≤ T.degCount (j+1)) then (1:Nat) else 0)) := by
    have hn := T.nonempty
    have h := Finset.sum_range_succ' (f := fun k =>
      ((if (1 ≤ k ∧ 1 ≤ T.degCount k) then (1:Nat) else 0) +
       (if (1 ≤ k ∧ 2 ≤ T.degCount k) then (1:Nat) else 0))) (n := T.n - 1)
    have hn' : T.n - 1 + 1 = T.n := by omega
    simpa [hn', Nat.add_comm] using h
  rw [T.degreeCount_eq_sum_indicator 1, T.degreeCount_eq_sum_indicator 2,
    ← Finset.sum_add_distrib, hsplit2]
  have hle : (∑ j ∈ Finset.range (T.n - 1),
        ((if (1 ≤ j+1 ∧ 1 ≤ T.degCount (j+1)) then (1:Nat) else 0) +
         (if (1 ≤ j+1 ∧ 2 ≤ T.degCount (j+1)) then (1:Nat) else 0))) ≤
      ∑ j ∈ Finset.range (T.n - 1), T.degCount (j+1) := by
    apply Finset.sum_le_sum
    intro j _
    have hk : 1 ≤ j+1 := by omega
    by_cases h1 : 1 ≤ T.degCount (j+1)
    · by_cases h2 : 2 ≤ T.degCount (j+1)
      · simp only [hk, h1, h2, and_self, if_true]
      · simp only [hk, h1, h2, and_self, and_false, if_true, if_false]
    · have h2 : ¬ 2 ≤ T.degCount (j+1) := by omega
      simp only [hk, h1, h2, and_self, and_false, if_false]
      exact Nat.zero_le _
  have hsum' : (∑ j ∈ Finset.range (T.n - 1), T.degCount (j+1)) =
      (T.children T.root).sum (fun u => (T.children u).card) := by
    rw [← T.degCount_zero'] at hsum
    omega
  omega

theorem degCount_eq_of_one_le_one (T : RootedTree) (h1 : T.degCount 1 ≤ 1)
    {k : Nat} (hk : 1 ≤ k) :
    T.degCount k = (if k ≤ T.degreeCount 1 then 1 else 0) := by
  have hle : T.degCount k ≤ 1 := le_trans (T.degCount_anti hk) h1
  have hiff := T.le_degCount_iff_le_degreeCount (a := 1) (by decide) (k := k) hk
  by_cases h : k ≤ T.degreeCount 1
  · have hge : 1 ≤ T.degCount k := hiff.mpr h
    simp [h]; omega
  · have hlt : ¬ 1 ≤ T.degCount k := fun hh => h (hiff.mp hh)
    simp [h]; omega

theorem degCount_le_pred (T : RootedTree) (k : Nat) :
    T.degCount k ≤ T.n - 1 := by
  have hanti := T.degCount_anti (Nat.zero_le k)
  rw [T.degCount_zero'] at hanti
  have hc := T.children_card_lt_n T.root
  omega

theorem degCount_eq_zero_of_le_zero (T : RootedTree) {m k : Nat}
    (hm : T.degCount m = 0) (hkm : m ≤ k) : T.degCount k = 0 := by
  have h := T.degCount_anti hkm
  omega

theorem degCount_card_one (T : RootedTree)
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (hd : T.degCount 0 = 1) (k : Nat) :
    T.degCount k = (if k ≤ T.n - 2 then 1 else 0) := by
  classical
  have hsize := T.height_two_size hh
  rw [← T.degCount_zero', hd] at hsize
  obtain ⟨u, hu⟩ : ∃ u, T.children T.root = {u} := Finset.card_eq_one.mp (by
    rw [← T.degCount_zero']; exact hd)
  have hsize2 : T.n = 2 + (T.children u).card := by
    rw [hu] at hsize
    simpa using hsize
  have hchild : (T.children u).card = T.n - 2 := by omega
  unfold degCount
  rw [hu]
  have hfilt : ({u} : Finset (Fin T.n)).filter (fun v => k ≤ (T.children v).card) =
      if k ≤ (T.children u).card then {u} else ∅ := by
    rw [Finset.filter_singleton]
  rw [hfilt]
  by_cases h : k ≤ (T.children u).card
  · have h' : k ≤ T.n - 2 := by omega
    simp [h, h']
  · have h' : ¬ k ≤ T.n - 2 := by omega
    simp [h, h']

end WeakTree3.RootedTree
