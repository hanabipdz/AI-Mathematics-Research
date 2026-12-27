import Tree3SpiderTools
import Tree3Path3Tail

/-! The F(1,1,1) opening: spider classification and tail bounds. -/
set_option maxHeartbeats 12000000
namespace WeakTree3
namespace F111Case
open WeakTree3.RootedTree

def parentCode5 (a b c : Nat)
    (ha : a < 2) (hb : b < 3) (hc : c < 4) : Openings.ParentCode 5 :=
  Path3Case.parentCode5 a b c ha hb hc

def canonP5 : RootedTree :=
  Openings.fromCode 5 (by decide) (parentCode5 1 2 3 (by decide) (by decide) (by decide))
def canon31 : RootedTree :=
  Openings.fromCode 5 (by decide) (parentCode5 1 2 0 (by decide) (by decide) (by decide))
def canon22 : RootedTree := Path3Case.canonC
def canon211 : RootedTree := Path3Case.canonB
def canon1111 : RootedTree := Path3Case.canonA

theorem canonP5_n : canonP5.n = 5 := rfl
theorem canon31_n : canon31.n = 5 := rfl
theorem canon22_n : canon22.n = 5 := rfl
theorem canon211_n : canon211.n = 5 := rfl
theorem canon1111_n : canon1111.n = 5 := rfl

theorem canonP5_noF111 : ¬ Embeds (Shape.fork 1 1 1).tree canonP5 := by
  rw [← Openings.bemb_iff]; native_decide
theorem canon31_noF111 : ¬ Embeds (Shape.fork 1 1 1).tree canon31 := by
  rw [← Openings.bemb_iff]; native_decide
theorem canon22_noF111 : ¬ Embeds (Shape.fork 1 1 1).tree canon22 := by
  rw [← Openings.bemb_iff]; native_decide
theorem canon211_noF111 : ¬ Embeds (Shape.fork 1 1 1).tree canon211 := by
  rw [← Openings.bemb_iff]; native_decide
theorem canon1111_noF111 : ¬ Embeds (Shape.fork 1 1 1).tree canon1111 := by
  rw [← Openings.bemb_iff]; native_decide

theorem canonP5_c1 : canonP5.spiderCount 1 = 1 := by native_decide
theorem canonP5_c2 : canonP5.spiderCount 2 = 1 := by native_decide
theorem canonP5_c3 : canonP5.spiderCount 3 = 1 := by native_decide
theorem canonP5_c4 : canonP5.spiderCount 4 = 1 := by native_decide
theorem canonP5_rcard : canonP5.rootChildren.card = 1 := by native_decide

theorem canon31_c1 : canon31.spiderCount 1 = 2 := by native_decide
theorem canon31_c2 : canon31.spiderCount 2 = 1 := by native_decide
theorem canon31_c3 : canon31.spiderCount 3 = 1 := by native_decide
theorem canon31_c4 : canon31.spiderCount 4 = 0 := by native_decide

theorem canon22_c1 : canon22.spiderCount 1 = 2 := by native_decide
theorem canon22_c2 : canon22.spiderCount 2 = 2 := by native_decide
theorem canon22_c3 : canon22.spiderCount 3 = 0 := by native_decide

theorem canon211_c1 : canon211.spiderCount 1 = 3 := by native_decide
theorem canon211_c2 : canon211.spiderCount 2 = 1 := by native_decide
theorem canon211_c3 : canon211.spiderCount 3 = 0 := by native_decide

theorem canon1111_c1 : canon1111.spiderCount 1 = 4 := by native_decide
theorem canon1111_c2 : canon1111.spiderCount 2 = 0 := by native_decide

def SecondCheck (n : Nat) (hn : 0 < n) : Prop :=
  ∀ p : Openings.ParentCode n,
    ¬ Openings.BEmb (Shape.fork 1 1 1).tree (Openings.fromCode n hn p) →
      Openings.BEmb (Openings.fromCode n hn p) canonP5 ∨
      Openings.BEmb (Openings.fromCode n hn p) canon31 ∨
      Openings.BEmb (Openings.fromCode n hn p) canon22 ∨
      Openings.BEmb (Openings.fromCode n hn p) canon211 ∨
      Openings.BEmb (Openings.fromCode n hn p) canon1111

theorem secondCheck_small (n : Nat) (hn : 0 < n) (h : n ≤ 5) :
    SecondCheck n hn := by
  interval_cases n <;> unfold SecondCheck canonP5 canon31 canon22 canon211 canon1111 <;>
    native_decide +revert

theorem second_expansion (T : RootedTree) (h : T.n ≤ 5)
    (hno : ¬ Embeds (Shape.fork 1 1 1).tree T) :
    Embeds T canonP5 ∨ Embeds T canon31 ∨ Embeds T canon22 ∨
      Embeds T canon211 ∨ Embeds T canon1111 := by
  have hc := secondCheck_small T.n T.nonempty h (Openings.codeOf T)
  rw [Openings.fromCode_codeOf] at hc
  have hh := hc (by rwa [Openings.bemb_iff])
  simpa only [Openings.bemb_iff] using hh

/-! Canonical threshold embedding lemmas. -/

theorem embeds_canonP5_of_count4 {T : RootedTree}
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T) (h4 : 1 ≤ T.spiderCount 4) :
    Embeds canonP5 T := by
  apply embeds_of_spider_threshold canonP5_noF111 hT111
  intro k hk
  by_cases hk4 : k ≤ 4
  · have hc_le : canonP5.spiderCount k ≤ 1 := by
      have := canonP5.spiderCount_le_rootChildren_card k
      rw [canonP5_rcard] at this
      exact this
    have hTge : 1 ≤ T.spiderCount k := le_trans h4 (T.spiderCount_anti hk4)
    omega
  · have hzero : canonP5.spiderCount k = 0 := by
      apply canonP5.spiderCount_eq_zero_of_le_n
      rw [canonP5_n]; omega
    rw [hzero]; exact Nat.zero_le _

theorem embeds_canon31_of_counts {T : RootedTree}
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (h1 : 2 ≤ T.spiderCount 1) (h2 : 1 ≤ T.spiderCount 2)
    (h3 : 1 ≤ T.spiderCount 3) : Embeds canon31 T := by
  apply embeds_of_spider_threshold canon31_noF111 hT111
  intro k hk
  by_cases hk1 : k = 1
  · subst k; rw [canon31_c1]; exact h1
  · by_cases hk2 : k = 2
    · subst k; rw [canon31_c2]; exact h2
    · by_cases hk3 : k = 3
      · subst k; rw [canon31_c3]; exact h3
      · rw [canon31.spiderCount_eq_zero_of_zero canon31_c4 (by omega)]
        exact Nat.zero_le _

theorem embeds_canon22_of_counts {T : RootedTree}
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (h1 : 2 ≤ T.spiderCount 1) (h2 : 2 ≤ T.spiderCount 2) : Embeds canon22 T := by
  apply embeds_of_spider_threshold canon22_noF111 hT111
  intro k hk
  by_cases hk1 : k = 1
  · subst k; rw [canon22_c1]; exact h1
  · by_cases hk2 : k = 2
    · subst k; rw [canon22_c2]; exact h2
    · rw [canon22.spiderCount_eq_zero_of_zero canon22_c3 (by omega)]
      exact Nat.zero_le _

theorem embeds_canon211_of_counts {T : RootedTree}
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (h1 : 3 ≤ T.spiderCount 1) (h2 : 1 ≤ T.spiderCount 2) : Embeds canon211 T := by
  apply embeds_of_spider_threshold canon211_noF111 hT111
  intro k hk
  by_cases hk1 : k = 1
  · subst k; rw [canon211_c1]; exact h1
  · by_cases hk2 : k = 2
    · subst k; rw [canon211_c2]; exact h2
    · rw [canon211.spiderCount_eq_zero_of_zero canon211_c3 (by omega)]
      exact Nat.zero_le _

theorem embeds_canon1111_of_count1 {T : RootedTree}
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T) (h1 : 4 ≤ T.spiderCount 1) :
    Embeds canon1111 T := by
  apply embeds_of_spider_threshold canon1111_noF111 hT111
  intro k hk
  by_cases hk1 : k = 1
  · subst k; rw [canon1111_c1]; exact h1
  · rw [canon1111.spiderCount_eq_zero_of_zero canon1111_c2 (by omega)]
    exact Nat.zero_le _

/-! Tail bound for the path-five second shape. -/

theorem avoidP5_count4 {T : RootedTree}
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (hno : ¬ Embeds canonP5 T) : T.spiderCount 4 = 0 := by
  by_contra h
  exact hno (embeds_canonP5_of_count4 hT111 (by omega))

def encS0 (T : RootedTree) : Mixed.Item :=
  .fork ⟨T.spiderCount 3, T.spiderCount 1, T.spiderCount 2⟩

theorem encS0_embeds {S T : RootedTree}
    (hS111 : ¬ Embeds (Shape.fork 1 1 1).tree S)
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (hS4 : S.spiderCount 4 = 0) (hT4 : T.spiderCount 4 = 0)
    (hle : (encS0 S).le (encS0 T)) : Embeds S T := by
  simp only [encS0, Mixed.Item.le, ForkCode.le] at hle
  obtain ⟨h3, h1, h2⟩ := hle
  apply embeds_of_spider_threshold hS111 hT111
  intro k hk
  by_cases hk4 : k ≤ 4
  · interval_cases k
    · exact h1
    · exact h2
    · exact h3
    · rw [hS4, hT4]
  · rw [S.spiderCount_eq_zero_of_zero hS4 (by omega),
      T.spiderCount_eq_zero_of_zero hT4 (by omega)]

theorem tail_bound_S0 {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 6 seq)
    (h111 : ∀ i, ¬ Embeds (Shape.fork 1 1 1).tree (seq i))
    (hno : ∀ i, ¬ Embeds canonP5 (seq i)) :
    6 + n ≤ TargetBound + 4 := by
  classical
  by_cases hn0 : n = 0
  · subst n
    unfold TargetBound
    omega
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  let enc : Fin n → Mixed.Item := fun i => encS0 (seq i)
  have hz (i) : (seq i).spiderCount 4 = 0 := avoidP5_count4 (h111 i) (hno i)
  have hemb (i j) (hij : i < j) : (enc i).le (enc j) → Embeds (seq i) (seq j) :=
    fun hle => encS0_embeds (h111 i) (h111 j) (hz i) (hz j) hle
  have hcost (i) : (enc i).cost ≤ 6 + i.val := by
    have hsize := (seq i).spider_size_of_zero (hz i)
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsize
    have hb0 := hb.1 i
    dsimp [enc, encS0, Mixed.Item.cost, ForkCode.cost]
    omega
  have hfirst_sum : (seq ⟨0, hnpos⟩).spiderCount 1 +
      (seq ⟨0, hnpos⟩).spiderCount 2 + (seq ⟨0, hnpos⟩).spiderCount 3 ≤ 5 := by
    have hsize := (seq ⟨0, hnpos⟩).spider_size_of_zero (hz ⟨0, hnpos⟩)
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsize
    have hb0 : (seq ⟨0, hnpos⟩).n ≤ 6 := by
      have hbb := hb.1 (⟨0, hnpos⟩ : Fin n)
      simpa using hbb
    omega
  have hfirst1 : (seq ⟨0, hnpos⟩).spiderCount 1 ≤ 5 := by omega
  have hfirst2 : (seq ⟨0, hnpos⟩).spiderCount 2 ≤ 5 := by omega
  have hfirst3 : (seq ⟨0, hnpos⟩).spiderCount 3 ≤ 5 := by omega
  have hall (i) : (enc i).Allowed [0,1,2,3,4] (initial [0,1,2,3,4] []) := by
    have hg3lt5 : (seq i).spiderCount 3 < 5 := by
      by_cases hi0 : i.val = 0
      · have hsize := (seq i).spider_size_of_zero (hz i)
        norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsize
        have hb0 := hb.1 i
        have hanti1 := (seq i).spiderCount_anti (by decide : 1 ≤ 3)
        have hanti2 := (seq i).spiderCount_anti (by decide : 2 ≤ 3)
        omega
      · have hpos : 0 < i.val := by omega
        let i0 : Fin n := ⟨0, hnpos⟩
        have hlt : i0 < i := by change (0:Nat) < i.val; exact hpos
        have hnot : ¬ (enc i0).le (enc i) := fun hle => hb.2 i0 i hlt (hemb i0 i hlt hle)
        by_contra hge
        have hi3 : 5 ≤ (seq i).spiderCount 3 := Nat.le_of_not_gt hge
        have hi1 : 5 ≤ (seq i).spiderCount 1 :=
          le_trans hi3 ((seq i).spiderCount_anti (by decide : 1 ≤ 3))
        have hi2 : 5 ≤ (seq i).spiderCount 2 :=
          le_trans hi3 ((seq i).spiderCount_anti (by decide : 2 ≤ 3))
        have hle : (enc i0).le (enc i) := by
          simp only [enc, encS0, Mixed.Item.le, ForkCode.le]
          exact ⟨le_trans hfirst3 hi3,
            le_trans hfirst1 hi1,
            le_trans hfirst2 hi2⟩
        exact hnot hle
    have hg2ge3 : (seq i).spiderCount 3 ≤ (seq i).spiderCount 2 :=
      (seq i).spiderCount_anti (by decide : 2 ≤ 3)
    have hg1ge2 : (seq i).spiderCount 2 ≤ (seq i).spiderCount 1 :=
      (seq i).spiderCount_anti (by decide : 1 ≤ 2)
    change ForkCode.Allowed [0,1,2,3,4] (initial [0,1,2,3,4] [])
      (⟨(seq i).spiderCount 3, (seq i).spiderCount 1, (seq i).spiderCount 2⟩ : ForkCode)
    unfold ForkCode.Allowed
    have hget : ∀ m : Nat, m < 5 → [0,1,2,3,4].getD m 0 = m := by decide
    have hgetcaps : ∀ m : Nat, m < 5 →
        (initial [0,1,2,3,4] []).caps.getD m none = none := by decide
    refine ⟨by simpa using hg3lt5, ?_, hg1ge2, ?_⟩
    · rw [hget _ hg3lt5]
      exact hg2ge3
    · intro c hc
      rw [hgetcaps _ hg3lt5] at hc
      cases hc
  have ht := suffix_mixed_bound (t := 6) (B := 188)
    row_I_closed row_I_initial seq hb enc hcost hemb hall
  unfold TargetBound at ⊢
  omega

/-! Tail bound for the (2,2) second shape: a two-dimensional product. -/

theorem avoid22_count2_le_one {T : RootedTree}
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (hno : ¬ Embeds canon22 T) : T.spiderCount 2 ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ T.spiderCount 2 := by omega
  have h1 : 2 ≤ T.spiderCount 1 := le_trans h2 (T.spiderCount_anti (by decide : 1 ≤ 2))
  exact hno (embeds_canon22_of_counts hT111 h1 h2)

noncomputable def coord22A (T : RootedTree) : Nat := T.spiderOrder 1
def coord22B (T : RootedTree) : Nat := T.spiderCount 1

theorem embeds_of_coord22 {S T : RootedTree}
    (hS111 : ¬ Embeds (Shape.fork 1 1 1).tree S)
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (hS2 : S.spiderCount 2 ≤ 1) (hT2 : T.spiderCount 2 ≤ 1)
    (hA : coord22A S ≤ coord22A T) (hB : coord22B S ≤ coord22B T) :
    Embeds S T := by
  apply embeds_of_spider_threshold hS111 hT111
  intro k hk
  by_cases hk1 : k = 1
  · subst k
    simpa [coord22B] using hB
  · have hkgt : 2 ≤ k := by omega
    have hSle : S.spiderCount k ≤ 1 := le_trans (S.spiderCount_anti hkgt) hS2
    by_cases hpos : 1 ≤ S.spiderCount k
    · have hkA : k ≤ S.spiderOrder 1 :=
        (S.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide) (k := k) hk).mp hpos
      have hkAT : k ≤ T.spiderOrder 1 := le_trans hkA hA
      have hTpos : 1 ≤ T.spiderCount k :=
        (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide) (k := k) hk).mpr hkAT
      omega
    · omega

theorem coord22_sum_le_n {T : RootedTree} (h2 : T.spiderCount 2 ≤ 1) :
    coord22A T + coord22B T ≤ T.n := by
  classical
  unfold coord22A coord22B
  by_cases h0 : T.spiderCount 1 = 0
  · have hsize := T.spider_size_of_zero h0
    have hA0 : T.spiderOrder 1 = 0 := by
      unfold spiderOrder
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hkpos : 1 ≤ k := hk'.2.1
      have hle := T.spiderCount_anti hkpos
      omega
    rw [hA0, h0, hsize]
    simp
  · have hpos1 : 1 ≤ T.spiderCount 1 := by omega
    have hApos : 1 ≤ T.spiderOrder 1 :=
      (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide) (k := 1) (by decide)).mp hpos1
    let A := T.spiderOrder 1
    have hAeq : T.spiderOrder 1 = A := rfl
    have hm : T.spiderCount (A + 1) = 0 := by
      by_contra hnz
      have hpos : 1 ≤ T.spiderCount (A + 1) := by omega
      have hord := (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
        (k := A + 1) (by omega)).mp hpos
      omega
    have hsize := T.spider_size_of_zero hm
    have hA1 : A + 1 - 1 = A := by omega
    have hsize' : T.n = 1 + ∑ j ∈ Finset.range A, T.spiderCount (j + 1) := by
      simpa [hA1] using hsize
    have hA1' : A - 1 + 1 = A := by omega
    have hsplit := Finset.sum_range_succ' (f := fun j => T.spiderCount (j + 1))
      (n := A - 1)
    rw [hA1'] at hsplit
    have hshift : (∑ x ∈ Finset.range (A - 1), T.spiderCount (x + 1 + 1)) =
        ∑ j ∈ Finset.range (A - 1), T.spiderCount (j + 2) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
    rw [hshift] at hsplit
    have hsplit' : (∑ j ∈ Finset.range A, T.spiderCount (j + 1)) =
        T.spiderCount 1 + ∑ j ∈ Finset.range (A - 1), T.spiderCount (j + 2) := by
      simpa [Nat.add_comm, Nat.zero_add] using hsplit
    have hrest : (A - 1) ≤ ∑ j ∈ Finset.range (A - 1), T.spiderCount (j + 2) := by
      have hterm : ∀ j ∈ Finset.range (A - 1), (1:Nat) ≤ T.spiderCount (j + 2) := by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        apply (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
          (k := j + 2) (by omega)).mpr
        omega
      have hsum_le := Finset.sum_le_sum hterm
      simpa using hsum_le
    rw [hsize', hsplit']
    omega

theorem tail_bound_S2 {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 6 seq)
    (h111 : ∀ i, ¬ Embeds (Shape.fork 1 1 1).tree (seq i))
    (hno : ∀ i, ¬ Embeds canon22 (seq i)) :
    6 + n ≤ TargetBound + 4 := by
  classical
  let A : Fin n → Nat := fun i => coord22A (seq i)
  let B : Fin n → Nat := fun i => coord22B (seq i)
  have h2 (i) : (seq i).spiderCount 2 ≤ 1 := avoid22_count2_le_one (h111 i) (hno i)
  have hcost : ∀ i, A i + B i ≤ 6 + i.val := by
    intro i
    have hle := coord22_sum_le_n (h2 i)
    have hbnd := hb.1 i
    dsimp [A, B]
    omega
  have hbad : ∀ i j, i < j → ¬ (A i ≤ A j ∧ B i ≤ B j) := by
    intro i j hij hle
    exact hb.2 i j hij
      (embeds_of_coord22 (h111 i) (h111 j) (h2 i) (h2 j) hle.1 hle.2)
  have hprod := product2_bound (T := 6) A B hcost hbad
  unfold TargetBound at ⊢
  omega

/-! Tail bound for the star-four second shape: three sorted arm lengths. -/

theorem avoid1111_count1_le3 {T : RootedTree}
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (hno : ¬ Embeds canon1111 T) : T.spiderCount 1 ≤ 3 := by
  by_contra h
  have h4 : 4 ≤ T.spiderCount 1 := by omega
  exact hno (embeds_canon1111_of_count1 hT111 h4)

theorem spiderOrder_three_le_pred (T : RootedTree) :
    T.spiderOrder 1 + T.spiderOrder 2 + T.spiderOrder 3 ≤ T.n - 1 := by
  classical
  have hsum := T.sum_spiderOrder_Icc_le_sum_armLen 3
  have hsize := T.spider_size
  have hIcc : Finset.Icc 1 3 = ({1,2,3} : Finset Nat) := by decide
  rw [hIcc] at hsum
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, Nat.reduceEqDiff, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, or_self, not_false_eq_true, if_true, if_false] at hsum
  omega

noncomputable def encS4 (T : RootedTree) : Mixed.Item :=
  .fork ⟨T.spiderOrder 3, T.spiderOrder 1, T.spiderOrder 2⟩

theorem encS4_embeds {S T : RootedTree}
    (hS111 : ¬ Embeds (Shape.fork 1 1 1).tree S)
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (hS3 : S.spiderCount 1 ≤ 3) (hT3 : T.spiderCount 1 ≤ 3)
    (hle : (encS4 S).le (encS4 T)) : Embeds S T := by
  simp only [encS4, Mixed.Item.le, ForkCode.le] at hle
  obtain ⟨h3, h1, h2⟩ := hle
  apply embeds_of_spider_threshold hS111 hT111
  intro k hk
  have hSk3 : S.spiderCount k ≤ 3 := le_trans (S.spiderCount_anti hk) hS3
  let r := S.spiderCount k
  have hrle : r ≤ 3 := hSk3
  have hr03 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr03 with hr0 | hr1 | hr2 | hr3
  · have hSk : S.spiderCount k = 0 := by simpa [r] using hr0
    rw [hSk]
    exact Nat.zero_le _
  · have hSk : S.spiderCount k = 1 := by simpa [r] using hr1
    have hk1 : k ≤ S.spiderOrder 1 :=
      (S.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide) (k := k) hk).mp (by omega)
    have hT1 : 1 ≤ T.spiderCount k :=
      (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide) (k := k) hk).mpr
        (le_trans hk1 h1)
    omega
  · have hSk : S.spiderCount k = 2 := by simpa [r] using hr2
    have hk2 : k ≤ S.spiderOrder 2 :=
      (S.le_spiderCount_iff_le_spiderOrder (a := 2) (by decide) (k := k) hk).mp (by omega)
    have hk1 : k ≤ S.spiderOrder 1 :=
      le_trans hk2 (S.spiderOrder_anti (by decide : 1 ≤ 2))
    have hT1 : 1 ≤ T.spiderCount k :=
      (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide) (k := k) hk).mpr
        (le_trans hk1 h1)
    have hT2 : 2 ≤ T.spiderCount k :=
      (T.le_spiderCount_iff_le_spiderOrder (a := 2) (by decide) (k := k) hk).mpr
        (le_trans hk2 h2)
    omega
  · have hSk : S.spiderCount k = 3 := by simpa [r] using hr3
    have hk3 : k ≤ S.spiderOrder 3 :=
      (S.le_spiderCount_iff_le_spiderOrder (a := 3) (by decide) (k := k) hk).mp (by omega)
    have hk2 : k ≤ S.spiderOrder 2 :=
      le_trans hk3 (S.spiderOrder_anti (by decide : 2 ≤ 3))
    have hk1 : k ≤ S.spiderOrder 1 :=
      le_trans hk2 (S.spiderOrder_anti (by decide : 1 ≤ 2))
    have hT1 : 1 ≤ T.spiderCount k :=
      (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide) (k := k) hk).mpr
        (le_trans hk1 h1)
    have hT2 : 2 ≤ T.spiderCount k :=
      (T.le_spiderCount_iff_le_spiderOrder (a := 2) (by decide) (k := k) hk).mpr
        (le_trans hk2 h2)
    have hT3 : 3 ≤ T.spiderCount k :=
      (T.le_spiderCount_iff_le_spiderOrder (a := 3) (by decide) (k := k) hk).mpr
        (le_trans hk3 h3)
    omega

theorem tail_bound_S4 {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 6 seq)
    (h111 : ∀ i, ¬ Embeds (Shape.fork 1 1 1).tree (seq i))
    (hno : ∀ i, ¬ Embeds canon1111 (seq i)) :
    6 + n ≤ TargetBound + 4 := by
  classical
  by_cases hn0 : n = 0
  · subst n; unfold TargetBound; omega
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  let enc : Fin n → Mixed.Item := fun i => encS4 (seq i)
  have hc1 (i) : (seq i).spiderCount 1 ≤ 3 := avoid1111_count1_le3 (h111 i) (hno i)
  have hemb (i j) (hij : i < j) : (enc i).le (enc j) → Embeds (seq i) (seq j) :=
    fun hle => encS4_embeds (h111 i) (h111 j) (hc1 i) (hc1 j) hle
  have hcost (i) : (enc i).cost ≤ 6 + i.val := by
    have hsum := (seq i).sum_spiderOrder_Icc_le_sum_armLen 3
    have hsize := (seq i).spider_size
    have hIcc : Finset.Icc 1 3 = ({1,2,3} : Finset Nat) := by decide
    rw [hIcc] at hsum
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Nat.reduceEqDiff, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, or_self, not_false_eq_true, if_true, if_false] at hsum
    -- derive 1 + order1 + order2 + order3 ≤ n
    have hb0 := hb.1 i
    dsimp [enc, encS4, Mixed.Item.cost, ForkCode.cost]
    omega
  have hfirst_le5 (k : Nat) : (seq ⟨0, hnpos⟩).spiderOrder k ≤ 5 := by
    have hle := (seq ⟨0, hnpos⟩).spiderOrder_le_pred k
    have hb0 : (seq ⟨0, hnpos⟩).n ≤ 6 := by
      have hbb := hb.1 (⟨0, hnpos⟩ : Fin n)
      simpa using hbb
    omega
  have hall (i) : (enc i).Allowed [0,1,2,3,4] (initial [0,1,2,3,4] []) := by
    have hg3lt5 : (seq i).spiderOrder 3 < 5 := by
      by_cases hi0 : i.val = 0
      · have hb0 : (seq i).n ≤ 6 := by
          have hbb := hb.1 i
          change (seq i).n ≤ 6 + i.val at hbb
          omega
        have hsum3 := spiderOrder_three_le_pred (seq i)
        have ho2 : (seq i).spiderOrder 2 ≤ (seq i).spiderOrder 1 :=
          (seq i).spiderOrder_anti (by decide : 1 ≤ 2)
        have ho3 : (seq i).spiderOrder 3 ≤ (seq i).spiderOrder 2 :=
          (seq i).spiderOrder_anti (by decide : 2 ≤ 3)
        omega
      · have hpos : 0 < i.val := by omega
        let i0 : Fin n := ⟨0, hnpos⟩
        have hlt : i0 < i := by change (0:Nat) < i.val; exact hpos
        have hnot : ¬ (enc i0).le (enc i) := fun hle => hb.2 i0 i hlt (hemb i0 i hlt hle)
        by_contra hge
        have hi3 : 5 ≤ (seq i).spiderOrder 3 := Nat.le_of_not_gt hge
        have hi2 : 5 ≤ (seq i).spiderOrder 2 :=
          le_trans hi3 ((seq i).spiderOrder_anti (by decide : 2 ≤ 3))
        have hi1 : 5 ≤ (seq i).spiderOrder 1 :=
          le_trans hi2 ((seq i).spiderOrder_anti (by decide : 1 ≤ 2))
        have hle : (enc i0).le (enc i) := by
          simp only [enc, encS4, Mixed.Item.le, ForkCode.le]
          exact ⟨le_trans (hfirst_le5 3) hi3,
            le_trans (hfirst_le5 1) hi1,
            le_trans (hfirst_le5 2) hi2⟩
        exact hnot hle
    have hg2ge3 : (seq i).spiderOrder 3 ≤ (seq i).spiderOrder 2 :=
      (seq i).spiderOrder_anti (by decide : 2 ≤ 3)
    have hg1ge2 : (seq i).spiderOrder 2 ≤ (seq i).spiderOrder 1 :=
      (seq i).spiderOrder_anti (by decide : 1 ≤ 2)
    change ForkCode.Allowed [0,1,2,3,4] (initial [0,1,2,3,4] [])
      (⟨(seq i).spiderOrder 3, (seq i).spiderOrder 1, (seq i).spiderOrder 2⟩ : ForkCode)
    unfold ForkCode.Allowed
    have hget : ∀ m : Nat, m < 5 → [0,1,2,3,4].getD m 0 = m := by decide
    have hgetcaps : ∀ m : Nat, m < 5 →
        (initial [0,1,2,3,4] []).caps.getD m none = none := by decide
    refine ⟨by simpa using hg3lt5, ?_, hg1ge2, ?_⟩
    · rw [hget _ hg3lt5]
      exact hg2ge3
    · intro c hc
      rw [hgetcaps _ hg3lt5] at hc
      cases hc
  have ht := suffix_mixed_bound (t := 6) (B := 188)
    row_I_closed row_I_initial seq hb enc hcost hemb hall
  unfold TargetBound at ⊢
  omega

/-! Tail bound for the (3,1) second shape: row II-2 with one chain. -/

theorem avoid31_cases {T : RootedTree}
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (hno : ¬ Embeds canon31 T) :
    T.spiderCount 1 ≤ 1 ∨ T.spiderCount 3 = 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h3nz⟩ := h
  have h3 : 1 ≤ T.spiderCount 3 := by omega
  have h2 : 1 ≤ T.spiderCount 2 := le_trans h3 (T.spiderCount_anti (by decide : 2 ≤ 3))
  exact hno (embeds_canon31_of_counts hT111 (by omega) h2 h3)

theorem four_le_n_of_spiderCount_three_pos {T : RootedTree}
    (h3 : 1 ≤ T.spiderCount 3) : 4 ≤ T.n := by
  classical
  have hpos : 0 < T.spiderCount 3 := by omega
  unfold spiderCount at hpos
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  have hu' := Finset.mem_filter.mp hu
  have huchild := (T.mem_rootChildren u).mp hu'.1
  have hu0 : u ≠ T.root := ((T.mem_children u T.root).mp huchild).1
  have hle := T.armLen_le_pred hu0
  omega

noncomputable def encS1 (T : RootedTree) : Mixed.Item :=
  if T.spiderCount 3 = 0 then
    if T.spiderCount 2 = 0 then .fork ⟨0, T.spiderCount 1, 0⟩
    else .fork ⟨1, T.spiderCount 1, T.spiderCount 2⟩
  else .chain 5 (T.n - 4)

theorem encS1_cost_le (T : RootedTree) : (encS1 T).cost ≤ T.n + 1 := by
  classical
  by_cases h3 : T.spiderCount 3 = 0
  · by_cases h2 : T.spiderCount 2 = 0
    · have hsize2 := T.spider_size_of_zero (m := 2) h2
      norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsize2
      simp [encS1, h3, h2, Mixed.Item.cost, ForkCode.cost]
      omega
    · have hsize := T.spider_size_of_zero (m := 3) h3
      norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsize
      simp [encS1, h3, h2, Mixed.Item.cost, ForkCode.cost]
      omega
  · have h3pos : 1 ≤ T.spiderCount 3 := by omega
    have hn4 := four_le_n_of_spiderCount_three_pos h3pos
    simp [encS1, h3, Mixed.Item.cost]
    omega

theorem encS1_allowed {T : RootedTree}
    (hav : T.spiderCount 1 ≤ 1 ∨ T.spiderCount 3 = 0) :
    (encS1 T).Allowed [0,1] (initial [0,1] [5]) := by
  classical
  by_cases h3 : T.spiderCount 3 = 0
  · by_cases h2 : T.spiderCount 2 = 0
    · unfold encS1
      rw [if_pos h3, if_pos h2]
      exact Path3Case.fork_allowed_zero (a := T.spiderCount 1) (b := 0) rfl (Nat.zero_le _)
    · have h2pos : 1 ≤ T.spiderCount 2 := by omega
      have hle : T.spiderCount 2 ≤ T.spiderCount 1 := T.spiderCount_anti (by decide : 1 ≤ 2)
      unfold encS1
      rw [if_pos h3, if_neg h2]
      exact Path3Case.fork_allowed_one (a := T.spiderCount 1) (b := T.spiderCount 2) h2pos hle
  · unfold encS1
    rw [if_neg h3]
    simp [Mixed.Item.Allowed, initial]

theorem encS1_embeds {S T : RootedTree}
    (hS111 : ¬ Embeds (Shape.fork 1 1 1).tree S)
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (havS : S.spiderCount 1 ≤ 1 ∨ S.spiderCount 3 = 0)
    (havT : T.spiderCount 1 ≤ 1 ∨ T.spiderCount 3 = 0)
    (hle : (encS1 S).le (encS1 T)) : Embeds S T := by
  classical
  by_cases hS3 : S.spiderCount 3 = 0
  · by_cases hS2 : S.spiderCount 2 = 0
    · -- source is all length-one arms
      by_cases hT3 : T.spiderCount 3 = 0
      · by_cases hT2 : T.spiderCount 2 = 0
        · simp only [encS1, hS3, hS2, hT3, hT2, if_pos, Mixed.Item.le,
            ForkCode.le] at hle
          have hd : S.spiderCount 1 ≤ T.spiderCount 1 := hle.2.1
          apply embeds_of_spider_threshold hS111 hT111
          intro k hk
          by_cases hk1 : k = 1
          · subst k; exact hd
          · have hge2 : 2 ≤ k := by omega
            rw [S.spiderCount_eq_zero_of_zero hS2 hge2,
              T.spiderCount_eq_zero_of_zero hT2 hge2]
        · simp only [encS1, hS3, hS2, hT3, hT2, if_pos, if_neg, Mixed.Item.le,
            ForkCode.le] at hle
          have hd : S.spiderCount 1 ≤ T.spiderCount 1 := hle.2.1
          apply embeds_of_spider_threshold hS111 hT111
          intro k hk
          by_cases hk1 : k = 1
          · subst k; exact hd
          · have hge2 : 2 ≤ k := by omega
            rw [S.spiderCount_eq_zero_of_zero hS2 hge2]
            exact Nat.zero_le _
      · simp only [encS1, hS3, hS2, hT3, if_pos, if_neg, Mixed.Item.le] at hle
        exact False.elim hle
    · -- source has maximum arm length two
      by_cases hT3 : T.spiderCount 3 = 0
      · by_cases hT2 : T.spiderCount 2 = 0
        · simp only [encS1, hS3, hS2, hT3, hT2, if_pos, if_neg, Mixed.Item.le,
            ForkCode.le] at hle
          have h10 : (1:Nat) ≤ 0 := hle.1
          omega
        · simp only [encS1, hS3, hS2, hT3, hT2, if_pos, if_neg, Mixed.Item.le,
            ForkCode.le] at hle
          obtain ⟨_, h1, h2⟩ := hle
          apply embeds_of_spider_threshold hS111 hT111
          intro k hk
          by_cases hk1 : k = 1
          · subst k; exact h1
          · by_cases hk2 : k = 2
            · subst k; exact h2
            · have hge3 : 3 ≤ k := by omega
              rw [S.spiderCount_eq_zero_of_zero hS3 hge3,
                T.spiderCount_eq_zero_of_zero hT3 hge3]
      · simp only [encS1, hS3, hS2, hT3, if_pos, if_neg, Mixed.Item.le] at hle
        exact False.elim hle
  · -- source is a single long arm
    have hS1 : S.spiderCount 1 = 1 := by
      rcases havS with h | h3
      · have hpos : 1 ≤ S.spiderCount 3 := by omega
        have hle1 := S.spiderCount_anti (by decide : 1 ≤ 3)
        omega
      · exact False.elim (hS3 h3)
    have hSle1 : S.spiderCount 1 ≤ 1 := by omega
    by_cases hT3 : T.spiderCount 3 = 0
    · by_cases hT2 : T.spiderCount 2 = 0
      · simp [encS1, hS3, hT3, hT2, Mixed.Item.le] at hle
      · simp [encS1, hS3, hT3, hT2, Mixed.Item.le] at hle
      all_goals exact False.elim hle
    · simp only [encS1, hS3, hT3, if_neg, Mixed.Item.le] at hle
      have hlevel : S.n - 4 ≤ T.n - 4 := hle.2
      have hT1 : T.spiderCount 1 = 1 := by
        rcases havT with h | hzero
        · have hpos : 1 ≤ T.spiderCount 3 := by omega
          have hle1 := T.spiderCount_anti (by decide : 1 ≤ 3)
          omega
        · exact False.elim (hT3 hzero)
      have hTle1 : T.spiderCount 1 ≤ 1 := by omega
      have hS4 : 4 ≤ S.n := four_le_n_of_spiderCount_three_pos (by omega)
      have hT4 : 4 ≤ T.n := four_le_n_of_spiderCount_three_pos (by omega)
      have hSn := S.spider_order_one_eq_of_count_le_one hSle1
      have hTn := T.spider_order_one_eq_of_count_le_one hTle1
      have hSnT : S.n ≤ T.n := by omega
      have hord : S.spiderOrder 1 ≤ T.spiderOrder 1 := by omega
      apply embeds_of_spider_threshold hS111 hT111
      intro k hk
      have hSk_le : S.spiderCount k ≤ 1 := le_trans (S.spiderCount_anti hk) hSle1
      by_cases hpos : 1 ≤ S.spiderCount k
      · have hkS : k ≤ S.spiderOrder 1 :=
          (S.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide) (k := k) hk).mp hpos
        have hkTpos : 1 ≤ T.spiderCount k :=
          (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide) (k := k) hk).mpr
            (le_trans hkS hord)
        omega
      · omega

theorem tail_bound_S1 {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 6 seq)
    (h111 : ∀ i, ¬ Embeds (Shape.fork 1 1 1).tree (seq i))
    (hno : ∀ i, ¬ Embeds canon31 (seq i)) :
    6 + n ≤ TargetBound + 4 := by
  classical
  let enc : Fin n → Mixed.Item := fun i => encS1 (seq i)
  have hav (i) : (seq i).spiderCount 1 ≤ 1 ∨ (seq i).spiderCount 3 = 0 :=
    avoid31_cases (h111 i) (hno i)
  have hb7 : BudgetBad 7 seq := by
    constructor
    · intro i; have := hb.1 i; omega
    · exact hb.2
  have hemb (i j) (hij : i < j) : (enc i).le (enc j) → Embeds (seq i) (seq j) :=
    fun hle => encS1_embeds (h111 i) (h111 j) (hav i) (hav j) hle
  have hcost (i) : (enc i).cost ≤ 7 + i.val := by
    have hc := encS1_cost_le (seq i)
    have hb0 := hb.1 i
    dsimp [enc]
    omega
  have hall (i) : (enc i).Allowed [0,1] (initial [0,1] [5]) := encS1_allowed (hav i)
  have ht := suffix_mixed_bound (t := 7) (B := 50331644)
    row_II_2_closed row_II_2_initial seq hb7 enc hcost hemb hall
  unfold TargetBound at ⊢
  omega

/-! Tail bound for the (2,1,1) second shape: row II-3. -/

theorem avoid211_cases {T : RootedTree}
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (hno : ¬ Embeds canon211 T) :
    T.spiderCount 1 ≤ 2 ∨ T.spiderCount 2 = 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2nz⟩ := h
  have h2 : 1 ≤ T.spiderCount 2 := by omega
  exact hno (embeds_canon211_of_counts hT111 (by omega) h2)

theorem rootChildren_card_le_sum_armLen (T : RootedTree) :
    T.rootChildren.card ≤ (T.children T.root).sum (fun u => T.armLen u) := by
  classical
  have hterm : ∀ u ∈ T.rootChildren, (1:Nat) ≤ T.armLen u :=
    fun u _ => T.armLen_pos u
  have hsum := Finset.sum_le_sum hterm
  have hcard : (∑ u ∈ T.rootChildren, (1:Nat)) = T.rootChildren.card := by simp
  rw [hcard] at hsum
  have hrew : T.rootChildren = T.children T.root := T.rootChildren_eq_children
  simpa [hrew] using hsum

theorem spiderCount_one_eq_rootChildren_card (T : RootedTree) :
    T.spiderCount 1 = T.rootChildren.card := by
  rw [← T.spiderCount_zero_eq_one, T.spiderCount_zero', ← T.rootChildren_eq_children]

theorem fork_allowed_II3 {a b : Nat} (hba : b ≤ a) :
    ForkCode.Allowed [0] (initial [0] [4,5,6]) ⟨0, a, b⟩ := by
  unfold ForkCode.Allowed
  refine ⟨by simp, by simp, hba, ?_⟩
  intro c hc
  simp [initial] at hc

theorem chain_allowed_II3 (d j : Nat) (hd : d = 4 ∨ d = 5) :
    Mixed.Item.Allowed [0] (initial [0] [4,5,6]) (.chain d j) := by
  unfold Mixed.Item.Allowed
  rcases hd with rfl | rfl <;> simp [initial]

noncomputable def encS3 (T : RootedTree) : Mixed.Item :=
  if T.spiderCount 1 = 0 then .fork ⟨0, 0, 0⟩
  else if T.spiderCount 1 = 1 then
    if T.spiderOrder 1 ≤ 2 then .fork ⟨0, T.spiderOrder 1, 0⟩
    else .chain 5 (T.n - 4)
  else if T.spiderCount 1 = 2 then
    .fork ⟨0, T.spiderOrder 1, T.spiderOrder 2⟩
  else .chain 4 (T.spiderCount 1 - 3)

theorem encS3_cost_le (T : RootedTree) : (encS3 T).cost ≤ T.n + 1 := by
  classical
  by_cases h0 : T.spiderCount 1 = 0
  · have hsize := T.spider_size_of_zero (m := 1) h0
    simp at hsize
    simp [encS3, h0, Mixed.Item.cost, ForkCode.cost]
  · by_cases h1 : T.spiderCount 1 = 1
    · have hle1 : T.spiderCount 1 ≤ 1 := by omega
      have hord := T.spider_order_one_eq_of_count_le_one hle1
      by_cases hle2 : T.spiderOrder 1 ≤ 2
      · simp [encS3, h0, h1, hle2, Mixed.Item.cost, ForkCode.cost]
        omega
      · have hord3 : 3 ≤ T.spiderOrder 1 := by omega
        have hn4 : 4 ≤ T.n := by omega
        simp [encS3, h0, h1, hle2, Mixed.Item.cost]
        omega
    · by_cases h2 : T.spiderCount 1 = 2
      · have hsum2 := T.sum_spiderOrder_Icc_le_sum_armLen 2
        have hsize := T.spider_size
        have hIcc : Finset.Icc 1 2 = ({1,2} : Finset Nat) := by decide
        rw [hIcc] at hsum2
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Nat.reduceEqDiff, OfNat.ofNat_ne_zero,
          OfNat.ofNat_ne_one, or_self, not_false_eq_true, if_true, if_false] at hsum2
        simp [encS3, h0, h1, h2, Mixed.Item.cost, ForkCode.cost]
        omega
      · have hd : 3 ≤ T.spiderCount 1 := by omega
        have hcard : T.rootChildren.card = T.spiderCount 1 :=
          (spiderCount_one_eq_rootChildren_card T).symm
        have hle_arm := rootChildren_card_le_sum_armLen T
        have hsize := T.spider_size
        simp [encS3, h0, h1, h2, Mixed.Item.cost]
        omega

theorem encS3_allowed (T : RootedTree) :
    (encS3 T).Allowed [0] (initial [0] [4,5,6]) := by
  classical
  by_cases h0 : T.spiderCount 1 = 0
  · unfold encS3
    rw [if_pos h0]
    exact fork_allowed_II3 (a := 0) (b := 0) (by decide)
  · by_cases h1 : T.spiderCount 1 = 1
    · by_cases hle2 : T.spiderOrder 1 ≤ 2
      · unfold encS3
        rw [if_neg h0, if_pos h1, if_pos hle2]
        exact fork_allowed_II3 (a := T.spiderOrder 1) (b := 0) (Nat.zero_le _)
      · unfold encS3
        rw [if_neg h0, if_pos h1, if_neg hle2]
        exact chain_allowed_II3 5 _ (Or.inr rfl)
    · by_cases h2 : T.spiderCount 1 = 2
      · have hle : T.spiderOrder 2 ≤ T.spiderOrder 1 :=
          T.spiderOrder_anti (by decide : 1 ≤ 2)
        unfold encS3
        rw [if_neg h0, if_neg h1, if_pos h2]
        exact fork_allowed_II3 (a := T.spiderOrder 1) (b := T.spiderOrder 2) hle
      · unfold encS3
        rw [if_neg h0, if_neg h1, if_neg h2]
        exact chain_allowed_II3 4 _ (Or.inl rfl)

theorem encS3_embeds {S T : RootedTree}
    (hS111 : ¬ Embeds (Shape.fork 1 1 1).tree S)
    (hT111 : ¬ Embeds (Shape.fork 1 1 1).tree T)
    (havS : S.spiderCount 1 ≤ 2 ∨ S.spiderCount 2 = 0)
    (havT : T.spiderCount 1 ≤ 2 ∨ T.spiderCount 2 = 0)
    (hle : (encS3 S).le (encS3 T)) : Embeds S T := by
  classical
  by_cases hS0 : S.spiderCount 1 = 0
  · apply embeds_of_spider_threshold hS111 hT111
    intro k hk
    rw [S.spiderCount_eq_zero_of_zero hS0 hk]
    exact Nat.zero_le _
  · by_cases hS1 : S.spiderCount 1 = 1
    · by_cases hSord : S.spiderOrder 1 ≤ 2
      · -- source path with at most two vertices on its arm
        by_cases hT0 : T.spiderCount 1 = 0
        · simp [encS3, hS0, hS1, hSord, hT0, Mixed.Item.le, ForkCode.le] at hle
          have hordpos : 1 ≤ S.spiderOrder 1 := by
            have := (S.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
              (k := 1) (by decide)).mp (by omega)
            simpa using this
          omega
        · by_cases hT1 : T.spiderCount 1 = 1
          · by_cases hTord : T.spiderOrder 1 ≤ 2
            · simp [encS3, hS0, hS1, hSord, hT0, hT1, hTord, Mixed.Item.le,
                ForkCode.le] at hle
              have hordle : S.spiderOrder 1 ≤ T.spiderOrder 1 := hle
              apply embeds_of_spider_threshold hS111 hT111
              intro k hk
              have hSle : S.spiderCount k ≤ 1 := by
                have := S.spiderCount_anti hk
                omega
              by_cases hpos : 1 ≤ S.spiderCount k
              · have hkS : k ≤ S.spiderOrder 1 :=
                  (S.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
                    (k := k) hk).mp hpos
                have hTpos : 1 ≤ T.spiderCount k :=
                  (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
                    (k := k) hk).mpr (le_trans hkS hordle)
                omega
              · omega
            · by_cases hT0' : T.spiderCount 1 = 0 <;>
                simp [encS3, hS0, hS1, hSord, hT1, hTord, hT0', Mixed.Item.le] at hle
              -- target is a chain; impossible
          · by_cases hT2 : T.spiderCount 1 = 2
            · simp [encS3, hS0, hS1, hSord, hT0, hT1, hT2, Mixed.Item.le,
                ForkCode.le] at hle
              have hordle : S.spiderOrder 1 ≤ T.spiderOrder 1 := hle
              apply embeds_of_spider_threshold hS111 hT111
              intro k hk
              have hSle : S.spiderCount k ≤ 1 := by
                have := S.spiderCount_anti hk
                omega
              by_cases hpos : 1 ≤ S.spiderCount k
              · have hkS : k ≤ S.spiderOrder 1 :=
                  (S.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
                    (k := k) hk).mp hpos
                have hTpos : 1 ≤ T.spiderCount k :=
                  (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
                    (k := k) hk).mpr (le_trans hkS hordle)
                omega
              · omega
            · -- target chain4; impossible
              have hT2pos : 3 ≤ T.spiderCount 1 := by omega
              simp [encS3, hS0, hS1, hSord, hT0, hT1, hT2, Mixed.Item.le] at hle
      · -- source is a single long path
        have hSord3 : 3 ≤ S.spiderOrder 1 := by omega
        by_cases hT0 : T.spiderCount 1 = 0
        · simp [encS3, hS0, hS1, hSord, hT0, Mixed.Item.le] at hle
        · by_cases hT1 : T.spiderCount 1 = 1
          · by_cases hTord : T.spiderOrder 1 ≤ 2
            · simp [encS3, hS0, hS1, hSord, hT0, hT1, hTord, Mixed.Item.le] at hle
            · simp [encS3, hS0, hS1, hSord, hT0, hT1, hTord, Mixed.Item.le] at hle
              have hTord3 : 3 ≤ T.spiderOrder 1 := by omega
              have hS3pos : 1 ≤ S.spiderCount 3 :=
                (S.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
                  (k := 3) (by decide)).mpr hSord3
              have hT3pos : 1 ≤ T.spiderCount 3 :=
                (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
                  (k := 3) (by decide)).mpr hTord3
              have hS4 : 4 ≤ S.n := four_le_n_of_spiderCount_three_pos hS3pos
              have hT4 : 4 ≤ T.n := four_le_n_of_spiderCount_three_pos hT3pos
              have hSle1 : S.spiderCount 1 ≤ 1 := by omega
              have hTle1 : T.spiderCount 1 ≤ 1 := by omega
              have hSn := S.spider_order_one_eq_of_count_le_one hSle1
              have hTn := T.spider_order_one_eq_of_count_le_one hTle1
              have hSnT : S.n ≤ T.n := by omega
              have hordle : S.spiderOrder 1 ≤ T.spiderOrder 1 := by omega
              apply embeds_of_spider_threshold hS111 hT111
              intro k hk
              have hSle : S.spiderCount k ≤ 1 := by
                have := S.spiderCount_anti hk
                omega
              by_cases hpos : 1 ≤ S.spiderCount k
              · have hkS : k ≤ S.spiderOrder 1 :=
                  (S.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
                    (k := k) hk).mp hpos
                have hTpos : 1 ≤ T.spiderCount k :=
                  (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
                    (k := k) hk).mpr (le_trans hkS hordle)
                omega
              · omega
          · by_cases hT2 : T.spiderCount 1 = 2
            · simp [encS3, hS0, hS1, hSord, hT0, hT1, hT2, Mixed.Item.le] at hle
            · simp [encS3, hS0, hS1, hSord, hT0, hT1, hT2, Mixed.Item.le] at hle
    · by_cases hS2 : S.spiderCount 1 = 2
      · -- source has two arms
        by_cases hT0 : T.spiderCount 1 = 0
        · simp [encS3, hS0, hS1, hS2, hT0, Mixed.Item.le, ForkCode.le] at hle
          have hord2pos : 1 ≤ S.spiderOrder 2 := by
            have := (S.le_spiderCount_iff_le_spiderOrder (a := 2) (by decide)
              (k := 1) (by decide)).mp (by omega)
            simpa using this
          omega
        · by_cases hT1 : T.spiderCount 1 = 1
          · by_cases hTord : T.spiderOrder 1 ≤ 2
            · simp [encS3, hS0, hS1, hS2, hT0, hT1, hTord, Mixed.Item.le,
                ForkCode.le] at hle
              have hord2pos : 1 ≤ S.spiderOrder 2 := by
                have := (S.le_spiderCount_iff_le_spiderOrder (a := 2) (by decide)
                  (k := 1) (by decide)).mp (by omega)
                simpa using this
              omega
            · simp [encS3, hS0, hS1, hS2, hT0, hT1, hTord, Mixed.Item.le] at hle
          · by_cases hT2 : T.spiderCount 1 = 2
            · simp [encS3, hS0, hS1, hS2, hT0, hT1, hT2, Mixed.Item.le,
                ForkCode.le] at hle
              obtain ⟨h1, h2⟩ := hle
              apply embeds_of_spider_threshold hS111 hT111
              intro k hk
              have hSle2 : S.spiderCount k ≤ 2 := le_trans (S.spiderCount_anti hk) (by omega)
              by_cases hge1 : 1 ≤ S.spiderCount k
              · have hk1 : k ≤ S.spiderOrder 1 :=
                  (S.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
                    (k := k) hk).mp hge1
                by_cases hge2 : 2 ≤ S.spiderCount k
                · have hk2 : k ≤ S.spiderOrder 2 :=
                    (S.le_spiderCount_iff_le_spiderOrder (a := 2) (by decide)
                      (k := k) hk).mp hge2
                  have hT2 : 2 ≤ T.spiderCount k :=
                    (T.le_spiderCount_iff_le_spiderOrder (a := 2) (by decide)
                      (k := k) hk).mpr (le_trans hk2 h2)
                  omega
                · have hT1 : 1 ≤ T.spiderCount k :=
                    (T.le_spiderCount_iff_le_spiderOrder (a := 1) (by decide)
                      (k := k) hk).mpr (le_trans hk1 h1)
                  omega
              · omega
            · simp [encS3, hS0, hS1, hS2, hT0, hT1, hT2, Mixed.Item.le] at hle
      · -- source has at least three arms: only possible as a star
        have hS2zero : S.spiderCount 2 = 0 := by
          rcases havS with hle2 | hzero
          · omega
          · exact hzero
        have hSd : 3 ≤ S.spiderCount 1 := by omega
        by_cases hT0 : T.spiderCount 1 = 0
        · simp [encS3, hS0, hS1, hS2, hT0, Mixed.Item.le] at hle
        · by_cases hT1 : T.spiderCount 1 = 1
          · by_cases hTord : T.spiderOrder 1 ≤ 2
            · simp [encS3, hS0, hS1, hS2, hT0, hT1, hTord, Mixed.Item.le] at hle
            · simp [encS3, hS0, hS1, hS2, hT0, hT1, hTord, Mixed.Item.le] at hle
          · by_cases hT2 : T.spiderCount 1 = 2
            · simp [encS3, hS0, hS1, hS2, hT0, hT1, hT2, Mixed.Item.le] at hle
            · simp [encS3, hS0, hS1, hS2, hT0, hT1, hT2, Mixed.Item.le] at hle
              have hT2zero : T.spiderCount 2 = 0 := by
                rcases havT with hle2 | hzero
                · omega
                · exact hzero
              have hSd3 : 3 ≤ S.spiderCount 1 := by omega
              have hTd3 : 3 ≤ T.spiderCount 1 := by omega
              have hd1 : S.spiderCount 1 ≤ T.spiderCount 1 := by omega
              apply embeds_of_spider_threshold hS111 hT111
              intro k hk
              by_cases hk1 : k = 1
              · subst k; exact hd1
              · have hge2 : 2 ≤ k := by omega
                rw [S.spiderCount_eq_zero_of_zero hS2zero hge2,
                  T.spiderCount_eq_zero_of_zero hT2zero hge2]

theorem tail_bound_S3 {n : Nat} (seq : Fin n → RootedTree)
    (hb : BudgetBad 6 seq)
    (h111 : ∀ i, ¬ Embeds (Shape.fork 1 1 1).tree (seq i))
    (hno : ∀ i, ¬ Embeds canon211 (seq i)) :
    6 + n ≤ TargetBound + 4 := by
  classical
  let enc : Fin n → Mixed.Item := fun i => encS3 (seq i)
  have hav (i) : (seq i).spiderCount 1 ≤ 2 ∨ (seq i).spiderCount 2 = 0 :=
    avoid211_cases (h111 i) (hno i)
  have hb7 : BudgetBad 7 seq := by
    constructor
    · intro i; have := hb.1 i; omega
    · exact hb.2
  have hemb (i j) (hij : i < j) : (enc i).le (enc j) → Embeds (seq i) (seq j) :=
    fun hle => encS3_embeds (h111 i) (h111 j) (hav i) (hav j) hle
  have hcost (i) : (enc i).cost ≤ 7 + i.val := by
    have hc := encS3_cost_le (seq i)
    have hb0 := hb.1 i
    dsimp [enc]
    omega
  have hall (i) : (enc i).Allowed [0] (initial [0] [4,5,6]) := encS3_allowed (seq i)
  have ht := suffix_mixed_bound (t := 7) (B := 196604)
    row_II_3_closed row_II_3_initial seq hb7 enc hcost hemb hall
  unfold TargetBound at ⊢
  omega

theorem firstBound_f111 : FirstBound (.fork 1 1 1) := by
  intro len seq hb hl h0
  by_cases hlen2 : 2 ≤ len
  · classical
    let idx1 : Fin len := ⟨1, by omega⟩
    have hT1n : (seq idx1).n ≤ 5 := by
      have := hb.1 idx1
      change (seq idx1).n ≤ idx1.val + 4 at this
      omega
    have hno1 : ¬ Embeds (Shape.fork 1 1 1).tree (seq idx1) := by
      intro he
      have hlt : (⟨0, hl⟩ : Fin len) < idx1 := by
        change (0:Nat) < 1
        omega
      exact hb.2 ⟨0, hl⟩ idx1 hlt (by rw [h0]; exact he)
    have hexp := second_expansion (seq idx1) hT1n hno1
    have finish : ∀ (S : RootedTree), S.n = 5 → ¬ Embeds (Shape.fork 1 1 1).tree S →
        Embeds (seq idx1) S →
        (∀ {m : Nat} (tail : Fin m → RootedTree), BudgetBad 6 tail →
          (∀ i, ¬ Embeds (Shape.fork 1 1 1).tree (tail i)) →
          (∀ i, ¬ Embeds S (tail i)) →
          6 + m ≤ TargetBound + 4) →
        len ≤ TargetBound := by
      intro S hS5 hSno111 hEmb hTailBound
      let seq' : Fin len → RootedTree := replaceAt seq idx1 S
      have hb' : BadSequence seq' := by
        apply bad_replace_at hb idx1 S
        · have hidx : idx1.val = 1 := rfl
          omega
        · exact hEmb
        · intro i hi
          have hi0 : i = ⟨0, hl⟩ := by
            apply Fin.ext
            change i.val = 0
            have hi' : i.val < 1 := hi
            omega
          subst i
          rw [h0]
          exact hSno111
      let f : Fin (len - 2) → Fin len := fun k =>
        ⟨k.val + 2, by have := k.isLt; omega⟩
      let tail : Fin (len - 2) → RootedTree := fun k => seq' (f k)
      have hf_ne1 : ∀ k, f k ≠ idx1 := by
        intro k h
        have := congrArg Fin.val h
        change k.val + 2 = 1 at this
        omega
      have htail_bad : BudgetBad 6 tail := by
        constructor
        · intro k
          have hk := hb'.1 (f k)
          change (seq' (f k)).n ≤ 6 + k.val
          change (seq' (f k)).n ≤ (f k).val + 4 at hk
          have hv : (f k).val = k.val + 2 := rfl
          omega
        · intro i j hij
          have hlt : f i < f j := by
            change i.val + 2 < j.val + 2
            have := hij
            omega
          exact hb'.2 (f i) (f j) hlt
      have hseq'_f : ∀ k, seq' (f k) = seq (f k) := by
        intro k
        simp [seq', replaceAt, hf_ne1 k]
      have htail111 : ∀ i, ¬ Embeds (Shape.fork 1 1 1).tree (tail i) := by
        intro i he
        have hlt : (⟨0, hl⟩ : Fin len) < f i := by
          change (0:Nat) < i.val + 2
          omega
        have h0' : seq' ⟨0, hl⟩ = seq ⟨0, hl⟩ := by
          have hne : (⟨0, hl⟩ : Fin len) ≠ idx1 := by
            intro h
            have := congrArg Fin.val h
            change 0 = 1 at this
            omega
          simp [seq', replaceAt, hne]
        have he' : Embeds (seq' ⟨0, hl⟩) (seq' (f i)) := by
          rw [h0', h0]
          simpa [tail, hseq'_f i] using he
        exact hb'.2 ⟨0, hl⟩ (f i) hlt he'
      have htail_S : ∀ i, ¬ Embeds S (tail i) := by
        intro i he
        have hlt : idx1 < f i := by
          change (1:Nat) < i.val + 2
          omega
        have h1eq : seq' idx1 = S := by simp [seq', replaceAt]
        have he' : Embeds (seq' idx1) (seq' (f i)) := by
          rw [h1eq]
          simpa [hseq'_f i, tail] using he
        exact hb'.2 idx1 (f i) hlt he'
      have ht := hTailBound tail htail_bad htail111 htail_S
      omega
    rcases hexp with hP5 | h31 | h22 | h211 | h1111
    · exact finish canonP5 rfl canonP5_noF111 hP5
        (fun tail hb h111 hno => tail_bound_S0 tail hb h111 hno)
    · exact finish canon31 rfl canon31_noF111 h31
        (fun tail hb h111 hno => tail_bound_S1 tail hb h111 hno)
    · exact finish canon22 rfl canon22_noF111 h22
        (fun tail hb h111 hno => tail_bound_S2 tail hb h111 hno)
    · exact finish canon211 rfl canon211_noF111 h211
        (fun tail hb h111 hno => tail_bound_S3 tail hb h111 hno)
    · exact finish canon1111 rfl canon1111_noF111 h1111
        (fun tail hb h111 hno => tail_bound_S4 tail hb h111 hno)
  · unfold TargetBound
    omega

end F111Case
end WeakTree3
