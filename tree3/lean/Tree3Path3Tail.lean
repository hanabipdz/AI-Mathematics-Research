import Tree3StarTools
import Tree3BoundTools

/-! Tail bounds for the five canonical second shapes after P4. -/
set_option maxHeartbeats 10000000
namespace WeakTree3
namespace Path3Case
open WeakTree3.RootedTree

theorem avoidB_cases {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (hno : ¬ Embeds canonB T) :
    T.degCount 0 ≤ 2 ∨ T.degCount 1 = 0 := by
  by_contra h
  push_neg at h
  exact hno (embeds_canonB_of_deg hh (by omega) (by omega))

theorem avoidC_cases {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (hno : ¬ Embeds canonC T) :
    T.degCount 1 ≤ 1 := by
  by_contra h
  have h1 : 2 ≤ T.degCount 1 := by omega
  have h0 : 2 ≤ T.degCount 0 := le_trans h1 (T.degCount_anti (by decide : 0 ≤ 1))
  exact hno (embeds_canonC_of_deg hh h0 h1)

theorem exists_child_of_degCount_zero_eq_one {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (hd : T.degCount 0 = 1) :
    ∃ u : Fin T.n, u ∈ T.children T.root ∧ (T.children u).card = T.n - 2 := by
  classical
  have hcard : (T.children T.root).card = 1 := by
    rw [← T.degCount_zero']; exact hd
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
  have hsize := T.height_two_size hh
  rw [← T.degCount_zero', hd, hu] at hsize
  simp only [Finset.sum_singleton] at hsize
  refine ⟨u, ?_, by omega⟩
  rw [hu]
  simp

/-! ### Canonical B tail: a two-dimensional product. -/

noncomputable def coordB1 (T : RootedTree) : Nat :=
  if T.degCount 1 = 0 then T.degCount 0
  else if T.degCount 0 = 1 then T.n - 2
  else T.degreeCount 1

noncomputable def coordB2 (T : RootedTree) : Nat :=
  if T.degCount 1 = 0 then 0
  else if T.degCount 0 = 1 then 1
  else T.degreeCount 2 + 2

theorem embeds_of_coordB {S T : RootedTree}
    (hhS : ∀ v, S.parent (S.parent v) = S.root)
    (hhT : ∀ v, T.parent (T.parent v) = T.root)
    (havS : S.degCount 0 ≤ 2 ∨ S.degCount 1 = 0)
    (havT : T.degCount 0 ≤ 2 ∨ T.degCount 1 = 0)
    (hA : coordB1 S ≤ coordB1 T) (hB : coordB2 S ≤ coordB2 T) :
    Embeds S T := by
  classical
  by_cases hS1 : S.degCount 1 = 0
  · -- source is a star
    by_cases hT1 : T.degCount 1 = 0
    · have hAle : S.degCount 0 ≤ T.degCount 0 := by
        simpa [coordB1, coordB2, hS1, hT1] using hA
      apply star_source_embeds_of_children hhS hS1 T.root
      rw [← T.degCount_zero']
      exact hAle
    · have hTdpos : 0 < T.degCount 0 := by
        by_contra h0
        have hd0 : T.degCount 0 = 0 := by omega
        have hanti := T.degCount_anti (by decide : 0 ≤ 1)
        omega
      have hTd12 : T.degCount 0 = 1 ∨ T.degCount 0 = 2 := by
        rcases havT with hle | hzero
        · omega
        · exact False.elim (hT1 hzero)
      rcases hTd12 with hTd1 | hTd2
      · have hAle : S.degCount 0 ≤ T.n - 2 := by
          simpa [coordB1, coordB2, hS1, hT1, hTd1] using hA
        obtain ⟨u, hu, hcu⟩ := exists_child_of_degCount_zero_eq_one hhT hTd1
        apply star_source_embeds_of_children hhS hS1 u
        rw [hcu]
        exact hAle
      · have hAle : S.degCount 0 ≤ T.degreeCount 1 := by
          simpa [coordB1, coordB2, hS1, hT1, hTd2] using hA
        by_cases hdS0 : S.degCount 0 = 0
        · apply star_source_embeds_of_children hhS hS1 T.root
          rw [← T.degCount_zero']
          rw [hdS0]
          exact Nat.zero_le _
        · have hdSp : 1 ≤ S.degCount 0 := by omega
          have hpos : 1 ≤ T.degCount (S.degCount 0) :=
            (T.le_degCount_iff_le_degreeCount (a := 1) (by decide)
              (k := S.degCount 0) hdSp).mpr hAle
          unfold degCount at hpos
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          have hu' := Finset.mem_filter.mp hu
          exact star_source_embeds_of_children hhS hS1 u hu'.2
  · by_cases hSd1 : S.degCount 0 = 1
    · -- source is a one-child tree
      by_cases hT1 : T.degCount 1 = 0
      · have hcontra : (1:Nat) ≤ 0 := by
          simpa [coordB1, coordB2, hS1, hSd1, hT1] using hB
        omega
      · have hTdpos : 0 < T.degCount 0 := by
          by_contra h0
          have hd0 : T.degCount 0 = 0 := by omega
          have hanti := T.degCount_anti (by decide : 0 ≤ 1)
          omega
        have hTd12 : T.degCount 0 = 1 ∨ T.degCount 0 = 2 := by
          rcases havT with hle | hzero
          · omega
          · exact False.elim (hT1 hzero)
        rcases hTd12 with hTd1 | hTd2
        · have hAle : S.n - 2 ≤ T.n - 2 := by
            simpa [coordB1, coordB2, hS1, hSd1, hT1, hTd1] using hA
          have hSn : 2 ≤ S.n := by
            have := S.degCount_le_pred 0; omega
          have hTn : 2 ≤ T.n := by
            have := T.degCount_le_pred 0; omega
          have hAleN : S.n ≤ T.n := by omega
          apply embeds_of_threshold hhS
          intro k
          by_cases hk0 : k = 0
          · subst k
            rw [hSd1, hTd1]
          · have hkpos : 1 ≤ k := by omega
            rw [S.degCount_card_one hhS hSd1 k,
              T.degCount_card_one hhT hTd1 k]
            by_cases hk : k ≤ S.n - 2
            · have hkT : k ≤ T.n - 2 := by omega
              rw [if_pos hk, if_pos hkT]
            · rw [if_neg hk]
              exact Nat.zero_le _
        · have hAle : S.n - 2 ≤ T.degreeCount 1 := by
            simpa [coordB1, coordB2, hS1, hSd1, hT1, hTd2] using hA
          apply embeds_of_threshold hhS
          intro k
          by_cases hk0 : k = 0
          · subst k
            rw [hSd1, hTd2]
            decide
          · have hkpos : 1 ≤ k := by omega
            rw [S.degCount_card_one hhS hSd1 k]
            by_cases hk : k ≤ S.n - 2
            · have hTk : 1 ≤ T.degCount k :=
                (T.le_degCount_iff_le_degreeCount (a := 1) (by decide)
                  (k := k) hkpos).mpr (by omega)
              rw [if_pos hk]
              exact hTk
            · rw [if_neg hk]
              exact Nat.zero_le _
    · -- source has two root children
      have hSd2 : S.degCount 0 = 2 := by
        rcases havS with hle | hzero
        · have hanti := S.degCount_anti (by decide : 0 ≤ 1)
          have hpos : 0 < S.degCount 0 := by
            by_contra h0
            have hd0 : S.degCount 0 = 0 := by omega
            omega
          omega
        · exact False.elim (hS1 hzero)
      by_cases hT1 : T.degCount 1 = 0
      · have hcontra : S.degreeCount 2 + 2 ≤ 0 := by
          simpa [coordB1, coordB2, hS1, hSd1, hT1] using hB
        omega
      · have hTdpos : 0 < T.degCount 0 := by
          by_contra h0
          have hd0 : T.degCount 0 = 0 := by omega
          have hanti := T.degCount_anti (by decide : 0 ≤ 1)
          omega
        have hTd12 : T.degCount 0 = 1 ∨ T.degCount 0 = 2 := by
          rcases havT with hle | hzero
          · omega
          · exact False.elim (hT1 hzero)
        rcases hTd12 with hTd1 | hTd2
        · have hcontra : S.degreeCount 2 + 2 ≤ 1 := by
            simpa [coordB1, coordB2, hS1, hSd1, hT1, hTd1] using hB
          omega
        · have h1 : S.degreeCount 1 ≤ T.degreeCount 1 := by
            simpa [coordB1, coordB2, hS1, hSd1, hT1, hTd2] using hA
          have hB' : S.degreeCount 2 + 2 ≤ T.degreeCount 2 + 2 := by
            simpa [coordB1, coordB2, hS1, hSd1, hT1, hTd2] using hB
          have h2 : S.degreeCount 2 ≤ T.degreeCount 2 := by omega
          exact embeds_of_degreeCount_two hSd2 hTd2 h1 h2 hhS

theorem coordB_sum_le {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (hav : T.degCount 0 ≤ 2 ∨ T.degCount 1 = 0) :
    coordB1 T + coordB2 T ≤ T.n - 1 := by
  by_cases h1 : T.degCount 1 = 0
  · simp [coordB1, coordB2, h1]
    have := T.degCount_le_pred 0
    omega
  · have hdpos : 0 < T.degCount 0 := by
      by_contra h0
      have hd0 : T.degCount 0 = 0 := by omega
      have hanti := T.degCount_anti (by decide : 0 ≤ 1)
      omega
    have hd12 : T.degCount 0 = 1 ∨ T.degCount 0 = 2 := by
      rcases hav with hle | hzero
      · omega
      · exact False.elim (h1 hzero)
    rcases hd12 with hd1 | hd2
    · simp [coordB1, coordB2, h1, hd1]
      have := T.degCount_le_pred 0
      omega
    · simp [coordB1, coordB2, h1, hd2]
      have h12 := T.degreeCount_one_add_two_le_sum_children
      have hsize := T.height_two_size hh
      have hcard : (T.children T.root).card = 2 := by
        rw [← T.degCount_zero']; exact hd2
      omega

theorem tail_bound_B {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 6 seq)
    (hp4 : ∀ i, ¬ Embeds (Shape.path 3).tree (seq i))
    (hnoB : ∀ i, ¬ Embeds canonB (seq i)) :
    6 + n ≤ TargetBound + 4 := by
  classical
  let A : Fin n → Nat := fun i => coordB1 (seq i)
  let B : Fin n → Nat := fun i => coordB2 (seq i)
  have hh (i) : ∀ v, (seq i).parent ((seq i).parent v) = (seq i).root :=
    (seq i).parent_two_eq_root (hp4 i)
  have hav (i) : (seq i).degCount 0 ≤ 2 ∨ (seq i).degCount 1 = 0 :=
    avoidB_cases (hh i) (hnoB i)
  have hcost : ∀ i, A i + B i ≤ 5 + i.val := by
    intro i
    dsimp [A, B]
    have hle := coordB_sum_le (hh i) (hav i)
    have hbnd := hb.1 i
    omega
  have hbad : ∀ i j, i < j → ¬ (A i ≤ A j ∧ B i ≤ B j) := by
    intro i j hij hle
    exact hb.2 i j hij
      (embeds_of_coordB (hh i) (hh j) (hav i) (hav j) hle.1 hle.2)
  have hprod := product2_bound (T := 5) A B hcost hbad
  unfold TargetBound at ⊢
  omega

/-! ### Canonical C tail: another two-dimensional product. -/

noncomputable def coordC1 (T : RootedTree) : Nat :=
  if T.degCount 1 = 0 then T.degCount 0 else T.degreeCount 1

noncomputable def coordC2 (T : RootedTree) : Nat :=
  if T.degCount 1 = 0 then 0 else T.degCount 0

theorem embeds_of_coordC {S T : RootedTree}
    (hhS : ∀ v, S.parent (S.parent v) = S.root)
    (hhT : ∀ v, T.parent (T.parent v) = T.root)
    (havS : S.degCount 1 ≤ 1) (havT : T.degCount 1 ≤ 1)
    (hA : coordC1 S ≤ coordC1 T) (hB : coordC2 S ≤ coordC2 T) :
    Embeds S T := by
  classical
  by_cases hS1 : S.degCount 1 = 0
  · by_cases hT1 : T.degCount 1 = 0
    · have hAle : S.degCount 0 ≤ T.degCount 0 := by
        simpa [coordC1, coordC2, hS1, hT1] using hA
      apply star_source_embeds_of_children hhS hS1 T.root
      rw [← T.degCount_zero']
      exact hAle
    · have hAle : S.degCount 0 ≤ T.degreeCount 1 := by
        simpa [coordC1, coordC2, hS1, hT1] using hA
      by_cases hdS0 : S.degCount 0 = 0
      · apply star_source_embeds_of_children hhS hS1 T.root
        rw [← T.degCount_zero']
        rw [hdS0]
        exact Nat.zero_le _
      · have hdSp : 1 ≤ S.degCount 0 := by omega
        have hpos : 1 ≤ T.degCount (S.degCount 0) :=
          (T.le_degCount_iff_le_degreeCount (a := 1) (by decide)
            (k := S.degCount 0) hdSp).mpr hAle
        unfold degCount at hpos
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        have hu' := Finset.mem_filter.mp hu
        exact star_source_embeds_of_children hhS hS1 u hu'.2
  · have hSone : S.degCount 1 = 1 := by omega
    by_cases hT1 : T.degCount 1 = 0
    · have hdSpos : 1 ≤ S.degCount 0 := by
        have := S.degCount_anti (by decide : 0 ≤ 1)
        omega
      have hcontra : S.degCount 0 ≤ 0 := by
        simpa [coordC1, coordC2, hS1, hT1] using hB
      omega
    · have hTone : T.degCount 1 = 1 := by omega
      have hdSpos : 1 ≤ S.degCount 0 := by
        have := S.degCount_anti (by decide : 0 ≤ 1)
        omega
      have h1 : S.degreeCount 1 ≤ T.degreeCount 1 := by
        simpa [coordC1, coordC2, hS1, hT1] using hA
      have hd : S.degCount 0 ≤ T.degCount 0 := by
        simpa [coordC1, coordC2, hS1, hT1] using hB
      apply embeds_of_threshold hhS
      intro k
      by_cases hk0 : k = 0
      · subst k; exact hd
      · have hkpos : 1 ≤ k := by omega
        rw [S.degCount_eq_of_one_le_one havS hkpos,
          T.degCount_eq_of_one_le_one havT hkpos]
        by_cases hk : k ≤ S.degreeCount 1
        · have hkT : k ≤ T.degreeCount 1 := le_trans hk h1
          rw [if_pos hk, if_pos hkT]
        · rw [if_neg hk]
          exact Nat.zero_le _

theorem coordC_sum_le {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (hav : T.degCount 1 ≤ 1) :
    coordC1 T + coordC2 T ≤ T.n - 1 := by
  by_cases h1 : T.degCount 1 = 0
  · simp [coordC1, coordC2, h1]
    have := T.degCount_le_pred 0
    omega
  · simp [coordC1, coordC2, h1]
    have hle := T.degreeCount_le_sum_children (a := 1) (by decide)
    have hsize := T.height_two_size hh
    have hd := T.degCount_zero'
    omega

theorem tail_bound_C {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 6 seq)
    (hp4 : ∀ i, ¬ Embeds (Shape.path 3).tree (seq i))
    (hnoC : ∀ i, ¬ Embeds canonC (seq i)) :
    6 + n ≤ TargetBound + 4 := by
  classical
  let A : Fin n → Nat := fun i => coordC1 (seq i)
  let B : Fin n → Nat := fun i => coordC2 (seq i)
  have hh (i) : ∀ v, (seq i).parent ((seq i).parent v) = (seq i).root :=
    (seq i).parent_two_eq_root (hp4 i)
  have hav (i) : (seq i).degCount 1 ≤ 1 :=
    avoidC_cases (hh i) (hnoC i)
  have hcost : ∀ i, A i + B i ≤ 5 + i.val := by
    intro i
    dsimp [A, B]
    have hle := coordC_sum_le (hh i) (hav i)
    have hbnd := hb.1 i
    omega
  have hbad : ∀ i j, i < j → ¬ (A i ≤ A j ∧ B i ≤ B j) := by
    intro i j hij hle
    exact hb.2 i j hij
      (embeds_of_coordC (hh i) (hh j) (hav i) (hav j) hle.1 hle.2)
  have hprod := product2_bound (T := 5) A B hcost hbad
  unfold TargetBound at ⊢
  omega

/-! ### Canonical D tail: row II-2 with one chain. -/

theorem avoidD_cases {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (hno : ¬ Embeds canonD T) :
    T.degCount 0 ≤ 1 ∨ T.degCount 1 = 0 ∨ T.degCount 2 = 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h0, h1, h2⟩ := h
  exact hno (embeds_canonD_of_deg hh (by omega) (by omega) (by omega))

noncomputable def encD (T : RootedTree) : Mixed.Item :=
  if T.degCount 1 = 0 then .fork ⟨0, T.degCount 0, 0⟩
  else if T.degCount 0 = 1 ∧ 1 ≤ T.degCount 2 then
    .chain 5 (T.n - 4)
  else .fork ⟨1, T.degCount 0, T.degCount 1⟩

theorem encD_cost_le {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (hav : T.degCount 0 ≤ 1 ∨ T.degCount 1 = 0 ∨ T.degCount 2 = 0) :
    (encD T).cost ≤ T.n + 1 := by
  classical
  by_cases h1 : T.degCount 1 = 0
  · have hsize := T.height_two_n_eq_one_add_sum_range hh h1 (m := 1)
    simp only [Finset.sum_range_one] at hsize
    simp [encD, h1, Mixed.Item.cost, ForkCode.cost, hsize]
  · by_cases hch : T.degCount 0 = 1 ∧ 1 ≤ T.degCount 2
    · have hmem : ∃ u ∈ T.children T.root, 2 ≤ (T.children u).card := by
        have hpos : 0 < T.degCount 2 := by omega
        unfold degCount at hpos
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        exact ⟨u, Finset.mem_filter.mp hu⟩
      obtain ⟨u, hu, hdu⟩ := hmem
      have hsingle := Finset.single_le_sum (f := fun v => (T.children v).card)
        (fun v _ => Nat.zero_le _) hu
      have hsize := T.height_two_size hh
      have hroot : (T.children T.root).card = 1 := by
        rw [← T.degCount_zero']; exact hch.1
      have hn4 : 4 ≤ T.n := by omega
      simp [encD, h1, hch, Mixed.Item.cost]
      omega
    · have hg2 : T.degCount 2 = 0 := by
        rcases hav with hd0 | hg1 | hg2
        · have hd1 : T.degCount 0 = 1 := by
            have hanti := T.degCount_anti (by decide : 0 ≤ 1)
            omega
          by_contra hnz
          exact hch ⟨hd1, by omega⟩
        · exact False.elim (h1 hg1)
        · exact hg2
      have hsize := T.height_two_n_eq_one_add_sum_range hh hg2 (m := 2)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsize
      simp [encD, h1, hch, Mixed.Item.cost, ForkCode.cost]
      omega

theorem fork_allowed_zero {a b : Nat} (hb0 : b = 0) (hba : b ≤ a) :
    ForkCode.Allowed [0,1] (initial [0,1] [5]) ⟨0, a, b⟩ := by
  unfold ForkCode.Allowed
  refine ⟨by simp, ?_, hba, ?_⟩
  · rw [hb0]; exact Nat.zero_le _
  · intro c hc
    simp [initial] at hc

theorem fork_allowed_one {a b : Nat} (hb : 1 ≤ b) (hba : b ≤ a) :
    ForkCode.Allowed [0,1] (initial [0,1] [5]) ⟨1, a, b⟩ := by
  unfold ForkCode.Allowed
  refine ⟨by simp, ?_, hba, ?_⟩
  · simpa using hb
  · intro c hc
    simp [initial] at hc

theorem encD_allowed {T : RootedTree}
    (hav : T.degCount 0 ≤ 1 ∨ T.degCount 1 = 0 ∨ T.degCount 2 = 0) :
    (encD T).Allowed [0,1] (initial [0,1] [5]) := by
  classical
  by_cases h1 : T.degCount 1 = 0
  · unfold encD
    rw [if_pos h1]
    exact fork_allowed_zero (a := T.degCount 0) (b := 0) rfl (Nat.zero_le _)
  · by_cases hch : T.degCount 0 = 1 ∧ 1 ≤ T.degCount 2
    · unfold encD
      rw [if_neg h1, if_pos hch]
      simp [Mixed.Item.Allowed, initial]
    · have hg1pos : 1 ≤ T.degCount 1 := by omega
      have hle : T.degCount 1 ≤ T.degCount 0 := T.degCount_anti (by decide : 0 ≤ 1)
      unfold encD
      rw [if_neg h1, if_neg hch]
      exact fork_allowed_one (a := T.degCount 0) (b := T.degCount 1) hg1pos hle

theorem four_le_n_of_degCount_two_pos {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (h : 1 ≤ T.degCount 2) : 4 ≤ T.n := by
  classical
  have hpos : 0 < T.degCount 2 := by omega
  unfold degCount at hpos
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  have hu' := Finset.mem_filter.mp hu
  have hsingle := Finset.single_le_sum (f := fun v => (T.children v).card)
    (fun v _ => Nat.zero_le _) hu'.1
  have hsize := T.height_two_size hh
  have hcard : (T.children T.root).card = T.degCount 0 := (T.degCount_zero').symm
  have hroot : 1 ≤ T.degCount 0 := le_trans h (T.degCount_anti (by decide : 0 ≤ 2))
  omega

theorem encD_embeds {S T : RootedTree}
    (hhS : ∀ v, S.parent (S.parent v) = S.root)
    (hhT : ∀ v, T.parent (T.parent v) = T.root)
    (havS : S.degCount 0 ≤ 1 ∨ S.degCount 1 = 0 ∨ S.degCount 2 = 0)
    (havT : T.degCount 0 ≤ 1 ∨ T.degCount 1 = 0 ∨ T.degCount 2 = 0)
    (hle : (encD S).le (encD T)) : Embeds S T := by
  classical
  by_cases hS1 : S.degCount 1 = 0
  · -- star source
    by_cases hT1 : T.degCount 1 = 0
    · simp only [encD, hS1, hT1, if_true, Mixed.Item.le, ForkCode.le] at hle
      have hd : S.degCount 0 ≤ T.degCount 0 := hle.2.1
      apply star_source_embeds_of_children hhS hS1 T.root
      rw [← T.degCount_zero']
      exact hd
    · by_cases hTch : T.degCount 0 = 1 ∧ 1 ≤ T.degCount 2
      · simp only [encD, hS1, if_true, hT1, hTch, if_pos, if_false,
          Mixed.Item.le] at hle
        exact False.elim hle
      · simp only [encD, hS1, hT1, hTch, if_true, if_false, Mixed.Item.le,
          ForkCode.le] at hle
        have hd : S.degCount 0 ≤ T.degCount 0 := hle.2.1
        apply star_source_embeds_of_children hhS hS1 T.root
        rw [← T.degCount_zero']
        exact hd
  · by_cases hSch : S.degCount 0 = 1 ∧ 1 ≤ S.degCount 2
    · -- chain source
      by_cases hT1 : T.degCount 1 = 0
      · simp only [encD, hS1, hSch, hT1, if_neg, if_pos, if_true,
          Mixed.Item.le] at hle
        exact False.elim hle
      · by_cases hTch : T.degCount 0 = 1 ∧ 1 ≤ T.degCount 2
        · simp only [encD, hS1, hSch, hT1, hTch, if_neg, if_pos,
            Mixed.Item.le] at hle
          have hSn : S.n - 4 ≤ T.n - 4 := hle.2
          have hS4 : 4 ≤ S.n := four_le_n_of_degCount_two_pos hhS hSch.2
          have hT4 : 4 ≤ T.n := four_le_n_of_degCount_two_pos hhT hTch.2
          have hSnT : S.n ≤ T.n := by omega
          apply embeds_of_threshold hhS
          intro k
          by_cases hk0 : k = 0
          · subst k; rw [hSch.1, hTch.1]
          · have hkpos : 1 ≤ k := by omega
            rw [S.degCount_card_one hhS hSch.1 k,
              T.degCount_card_one hhT hTch.1 k]
            by_cases hk : k ≤ S.n - 2
            · have hkT : k ≤ T.n - 2 := by omega
              rw [if_pos hk, if_pos hkT]
            · rw [if_neg hk]
              exact Nat.zero_le _
        · simp only [encD, hS1, hSch, hT1, hTch, if_neg, if_pos, if_false,
            Mixed.Item.le] at hle
          exact False.elim hle
    · -- fork h=1 source
      have hSg2 : S.degCount 2 = 0 := by
        rcases havS with hd0 | hg1 | hg2
        · have hd1 : S.degCount 0 = 1 := by
            have hanti := S.degCount_anti (by decide : 0 ≤ 1)
            omega
          by_contra hnz
          have hpos : 1 ≤ S.degCount 2 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hnz)
          exact hSch ⟨hd1, hpos⟩
        · exact False.elim (hS1 hg1)
        · exact hg2
      by_cases hT1 : T.degCount 1 = 0
      · simp only [encD, hS1, hSch, hT1, if_neg, if_false, if_true,
          Mixed.Item.le, ForkCode.le] at hle
        have h10 : (1:Nat) ≤ 0 := hle.1
        omega
      · by_cases hTch : T.degCount 0 = 1 ∧ 1 ≤ T.degCount 2
        · simp only [encD, hS1, hSch, hT1, hTch, if_neg, if_false, if_pos,
            Mixed.Item.le] at hle
          exact False.elim hle
        · simp only [encD, hS1, hSch, hT1, hTch, if_neg, if_false,
            Mixed.Item.le, ForkCode.le] at hle
          have hTg2 : T.degCount 2 = 0 := by
            rcases havT with hd0 | hg1 | hg2
            · have hd1 : T.degCount 0 = 1 := by
                have hanti := T.degCount_anti (by decide : 0 ≤ 1)
                omega
              by_contra hnz
              have hpos : 1 ≤ T.degCount 2 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hnz)
              exact hTch ⟨hd1, hpos⟩
            · exact False.elim (hT1 hg1)
            · exact hg2
          have hd : S.degCount 0 ≤ T.degCount 0 := hle.2.1
          have hg1 : S.degCount 1 ≤ T.degCount 1 := hle.2.2
          apply embeds_of_threshold hhS
          intro k
          by_cases hk0 : k = 0
          · subst k; exact hd
          · by_cases hk1 : k = 1
            · subst k; exact hg1
            · have hge : 2 ≤ k := by omega
              rw [S.degCount_eq_zero_of_le_zero hSg2 hge,
                T.degCount_eq_zero_of_le_zero hTg2 hge]

theorem tail_bound_D {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 6 seq)
    (hp4 : ∀ i, ¬ Embeds (Shape.path 3).tree (seq i))
    (hnoD : ∀ i, ¬ Embeds canonD (seq i)) :
    6 + n ≤ TargetBound + 4 := by
  classical
  let enc : Fin n → Mixed.Item := fun i => encD (seq i)
  have hh (i) : ∀ v, (seq i).parent ((seq i).parent v) = (seq i).root :=
    (seq i).parent_two_eq_root (hp4 i)
  have hav (i) : (seq i).degCount 0 ≤ 1 ∨ (seq i).degCount 1 = 0 ∨
      (seq i).degCount 2 = 0 := avoidD_cases (hh i) (hnoD i)
  have hb7 : BudgetBad 7 seq := by
    constructor
    · intro i; have := hb.1 i; omega
    · exact hb.2
  have hcost (i) : (enc i).cost ≤ 7 + i.val := by
    have hc := encD_cost_le (hh i) (hav i)
    have hb0 := hb.1 i
    dsimp [enc]
    omega
  have hemb (i j) (hij : i < j) : (enc i).le (enc j) → Embeds (seq i) (seq j) :=
    fun hle => encD_embeds (hh i) (hh j) (hav i) (hav j) hle
  have hall (i) : (enc i).Allowed [0,1] (initial [0,1] [5]) :=
    encD_allowed (hav i)
  have ht := suffix_mixed_bound (t := 7) (B := 50331644)
    row_II_2_closed row_II_2_initial seq hb7 enc hcost hemb hall
  unfold TargetBound at ⊢
  omega

/-! ### Canonical E tail: row I three-dimensional counts. -/

theorem avoidE_zero {T : RootedTree}
    (hh : ∀ v, T.parent (T.parent v) = T.root)
    (hno : ¬ Embeds canonE T) :
    T.degCount 3 = 0 := by
  by_contra h
  have h3 : 1 ≤ T.degCount 3 := by omega
  exact hno (embeds_canonE_of_deg hh h3)

noncomputable def encE (T : RootedTree) : Mixed.Item :=
  .fork ⟨T.degCount 2, T.degCount 0, T.degCount 1⟩

theorem tail_bound_E {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 6 seq)
    (hp4 : ∀ i, ¬ Embeds (Shape.path 3).tree (seq i))
    (hnoE : ∀ i, ¬ Embeds canonE (seq i)) :
    6 + n ≤ TargetBound + 4 := by
  classical
  by_cases hn0 : n = 0
  · subst n
    unfold TargetBound
    omega
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  let enc : Fin n → Mixed.Item := fun i => encE (seq i)
  have hh (i) : ∀ v, (seq i).parent ((seq i).parent v) = (seq i).root :=
    (seq i).parent_two_eq_root (hp4 i)
  have hz (i) : (seq i).degCount 3 = 0 := avoidE_zero (hh i) (hnoE i)
  have hemb (i j) (hij : i < j) : (enc i).le (enc j) → Embeds (seq i) (seq j) := by
    intro hle
    simp only [enc, encE, Mixed.Item.le, ForkCode.le] at hle
    obtain ⟨h2, h0, h1⟩ := hle
    apply embeds_of_threshold (hh i)
    intro k
    by_cases hk3 : k ≤ 3
    · interval_cases k
      · exact h0
      · exact h1
      · exact h2
      · rw [hz i, hz j]
    · rw [RootedTree.degCount_eq_zero_of_le_zero (seq i) (hz i) (by omega),
        RootedTree.degCount_eq_zero_of_le_zero (seq j) (hz j) (by omega)]
  have hcost (i) : (enc i).cost ≤ 6 + i.val := by
    have hsize := (seq i).height_two_n_eq_one_add_sum_range (hh i) (hz i) (m := 3)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsize
    have hb0 := hb.1 i
    dsimp [enc, encE, Mixed.Item.cost, ForkCode.cost]
    omega
  have hfirst_le5 (k : Nat) : (seq ⟨0, hnpos⟩).degCount k ≤ 5 := by
    have h0 := RootedTree.degCount_le_pred (seq ⟨0, hnpos⟩) k
    have hb0 : (seq ⟨0, hnpos⟩).n ≤ 6 := by
      have := hb.1 (⟨0, hnpos⟩ : Fin n)
      simpa using this
    omega
  have hall (i) : (enc i).Allowed [0,1,2,3,4] (initial [0,1,2,3,4] []) := by
    have hg2lt5 : (seq i).degCount 2 < 5 := by
      by_cases hi0 : i.val = 0
      · have hsize := (seq i).height_two_n_eq_one_add_sum_range (hh i) (hz i) (m := 3)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsize
        have hb0 := hb.1 i
        have hanti1 := (seq i).degCount_anti (by decide : 1 ≤ 2)
        have hanti0 := (seq i).degCount_anti (by decide : 0 ≤ 2)
        omega
      · have hpos : 0 < i.val := by omega
        let i0 : Fin n := ⟨0, hnpos⟩
        have hlt : i0 < i := by
          change (0:Nat) < i.val; exact hpos
        have hnot : ¬ (enc i0).le (enc i) := fun hle => hb.2 i0 i hlt (hemb i0 i hlt hle)
        by_contra hge
        have hi2 : 5 ≤ (seq i).degCount 2 := Nat.le_of_not_gt hge
        have hi1 : 5 ≤ (seq i).degCount 1 :=
          le_trans hi2 ((seq i).degCount_anti (by decide : 1 ≤ 2))
        have hi0d : 5 ≤ (seq i).degCount 0 :=
          le_trans hi2 ((seq i).degCount_anti (by decide : 0 ≤ 2))
        have hle : (enc i0).le (enc i) := by
          simp only [enc, encE, Mixed.Item.le, ForkCode.le]
          exact ⟨le_trans (hfirst_le5 2) hi2,
            le_trans (hfirst_le5 0) hi0d,
            le_trans (hfirst_le5 1) hi1⟩
        exact hnot hle
    have hg1ge : (seq i).degCount 2 ≤ (seq i).degCount 1 :=
      (seq i).degCount_anti (by decide : 1 ≤ 2)
    have hg0ge : (seq i).degCount 1 ≤ (seq i).degCount 0 :=
      (seq i).degCount_anti (by decide : 0 ≤ 1)
    change ForkCode.Allowed [0,1,2,3,4] (initial [0,1,2,3,4] [])
      (⟨(seq i).degCount 2, (seq i).degCount 0, (seq i).degCount 1⟩ : ForkCode)
    unfold ForkCode.Allowed
    have hget : ∀ m : Nat, m < 5 → [0,1,2,3,4].getD m 0 = m := by decide
    have hgetcaps : ∀ m : Nat, m < 5 →
        (initial [0,1,2,3,4] []).caps.getD m none = none := by decide
    refine ⟨by simpa using hg2lt5, ?_, hg0ge, ?_⟩
    · rw [hget _ hg2lt5]
      exact hg1ge
    · intro c hc
      rw [hgetcaps _ hg2lt5] at hc
      cases hc
  have ht := suffix_mixed_bound (t := 6) (B := 188)
    row_I_closed row_I_initial seq hb enc hcost hemb hall
  unfold TargetBound at ⊢
  omega

/-! ### Canonical A tail: finite codes when all degrees are at most three. -/

theorem tail_bound_A {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 6 seq)
    (hp4 : ∀ i, ¬ Embeds (Shape.path 3).tree (seq i))
    (hnoA : ∀ i, ¬ Embeds canonA (seq i)) :
    6 + n ≤ TargetBound + 4 := by
  classical
  have hh (i) : ∀ v, (seq i).parent ((seq i).parent v) = (seq i).root :=
    (seq i).parent_two_eq_root (hp4 i)
  have hdeg (i) (w : Fin (seq i).n) : ((seq i).children w).card ≤ 3 := by
    by_contra h
    have h4 : 4 ≤ ((seq i).children w).card := by omega
    have hemb : Embeds canonA (seq i) := by
      apply star_source_embeds_of_children canonA_height2
        (canonA_deg_zero 1 (by decide)) w
      rw [canonA_deg0]
      exact h4
    exact hnoA i hemb
  have hd0 (i) : (seq i).degCount 0 ≤ 3 := by
    have := hdeg i (seq i).root
    rw [← RootedTree.degCount_zero'] at this
    exact this
  have hdk (i) (k) : (seq i).degCount k ≤ 3 :=
    le_trans ((seq i).degCount_anti (Nat.zero_le k)) (hd0 i)
  let code : Fin n → Fin 4 × Fin 4 × Fin 4 × Fin 4 := fun i =>
    (⟨(seq i).degCount 0, by have := hd0 i; omega⟩,
     ⟨(seq i).degCount 1, by have := hdk i 1; omega⟩,
     ⟨(seq i).degCount 2, by have := hdk i 2; omega⟩,
     ⟨(seq i).degCount 3, by have := hdk i 3; omega⟩)
  have hcode : Function.Injective code := by
    apply code_injective_of_bad seq hb.2 code
    intro i j hij heq
    have e0 : (seq i).degCount 0 = (seq j).degCount 0 :=
      congrArg (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 => p.1.val) heq
    have e1 : (seq i).degCount 1 = (seq j).degCount 1 :=
      congrArg (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 => p.2.1.val) heq
    have e2 : (seq i).degCount 2 = (seq j).degCount 2 :=
      congrArg (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 => p.2.2.1.val) heq
    have e3 : (seq i).degCount 3 = (seq j).degCount 3 :=
      congrArg (fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 => p.2.2.2.val) heq
    apply embeds_of_threshold (hh i)
    intro k
    by_cases hk3 : k ≤ 3
    · interval_cases k
      · rw [e0]
      · rw [e1]
      · rw [e2]
      · rw [e3]
    · rw [RootedTree.degCount_eq_zero_of_children_lt (seq i) (by
          intro u hu
          have := hdeg i u
          omega),
        RootedTree.degCount_eq_zero_of_children_lt (seq j) (by
          intro u hu
          have := hdeg j u
          omega)]
  have hlen : n ≤ Fintype.card (Fin 4 × Fin 4 × Fin 4 × Fin 4) := by
    simpa using Fintype.card_le_of_injective code hcode
  have hcard : Fintype.card (Fin 4 × Fin 4 × Fin 4 × Fin 4) = 256 := by
    norm_num [Fintype.card_prod]
  unfold TargetBound
  omega

end Path3Case
end WeakTree3
