import Tree3F022Main
import Tree3BoundTools

set_option maxHeartbeats 8000000
namespace WeakTree3
namespace RootedTree

theorem f022_tail_bound (n : Nat) (seq : Fin n → RootedTree)
    (hb : BudgetBad 6 seq)
    (hs : ∀ i, ¬ Embeds Shape.star3.tree (seq i))
    (hf : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (seq i)) :
    6 + n ≤ TargetBound + 4 := by
  classical
  by_cases hn0 : n = 0
  · subst n
    unfold TargetBound
    norm_num
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  let i0 : Fin n := ⟨0, hnpos⟩
  let m : Nat := n - 1
  have hm_eq : n = m + 1 := by dsimp [m]; omega
  let rest : Fin m → RootedTree := fun k =>
    seq ⟨k.val + 1, by have hk := k.isLt; dsimp [m] at hk; omega⟩
  have hbits_seq : ∀ i, ∀ x ∈ (seq i).word, x = 0 ∨ x = 1 :=
    fun i x hx => word_bit_mem _ (hs i) hx
  have hcost_seq : ∀ i, (seq i).word.length + (seq i).word.count 1 ≤ 5 + i.val := by
    intro i
    have h1 := word_cost_le_pred (seq i) (hs i)
    have h2 := hb.1 i
    omega
  have hbits_rest : ∀ k, ∀ x ∈ (rest k).word, x = 0 ∨ x = 1 := by
    intro k x hx
    exact hbits_seq _ x hx
  have hcost_rest : ∀ k, (rest k).word.length + (rest k).word.count 1 ≤ 6 + k.val := by
    intro k
    have h := hcost_seq ⟨k.val + 1, by have hk := k.isLt; dsimp [m] at hk; omega⟩
    change (rest k).word.length + (rest k).word.count 1 ≤ 6 + k.val
    dsimp [rest] at h ⊢
    omega
  have hbad_rest : ∀ i j, i < j → ¬ Embeds (rest i) (rest j) := by
    intro i j hij
    have hlt : (⟨i.val + 1, by have hi := i.isLt; dsimp [m] at hi; omega⟩ : Fin n) <
        ⟨j.val + 1, by have hj := j.isLt; dsimp [m] at hj; omega⟩ := by
      apply Fin.lt_def.mpr
      change i.val + 1 < j.val + 1
      have h := Fin.lt_def.mp hij
      omega
    exact hb.2 _ _ hlt
  have hs_rest : ∀ i, ¬ Embeds Shape.star3.tree (rest i) := fun i => hs _
  have hf_rest : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (rest i) := fun i => hf _
  let w0 := (seq i0).word
  have hw0bits : ∀ x ∈ w0, x = 0 ∨ x = 1 := hbits_seq i0
  have hw0cost : w0.length + w0.count 1 ≤ 5 := by
    have h := hcost_seq i0
    simpa [w0, i0] using h
  have hrest_avoid : ∀ k, ¬ WordLe w0 (rest k).word := by
    intro k hle
    have hlt : i0 < ⟨k.val + 1, by have hk := k.isLt; dsimp [m] at hk; omega⟩ := by
      apply Fin.lt_def.mpr
      change 0 < k.val + 1
      omega
    exact hb.2 i0 _ hlt
      (embeds_of_wordLe _ _ (hs i0) (hf i0) (hs _) (hf _) hle)
  have hcount_len : w0.count 1 ≤ w0.length := List.count_le_length
  have ho_cases : w0.count 1 = 0 ∨ w0.count 1 = 1 ∨ w0.count 1 = 2 := by omega
  rcases ho_cases with ho0 | ho1 | ho2
  · -- zero ones
    have hzw : w0 = List.replicate w0.length 0 := all_zero_of_count_zero hw0bits ho0
    let L := w0.length
    have hL5 : L ≤ 5 := by dsimp [L]; omega
    have havoid0 : ∀ k, ¬ WordLe (List.replicate L 0) (rest k).word := by
      intro k hle
      apply hrest_avoid k
      rw [hzw]
      exact hle
    have hbm := tail_o0_bound m L rest hbits_rest havoid0 hbad_rest hs_rest hf_rest
    have hpow : 2 ^ L ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide : 0 < 2) hL5
    have hn : n ≤ 33 := by rw [hm_eq]; omega
    unfold TargetBound
    omega
  · -- one one
    obtain ⟨a, b, hform⟩ := exists_form_of_count_one hw0bits ho1
    have hlenform := congrArg List.length hform
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlenform
    have hab : a + b ≤ 3 := by omega
    have havoid1 : ∀ k, ¬ WordLe (List.replicate a 0 ++ [1] ++ List.replicate b 0)
        (rest k).word := by
      intro k hle
      apply hrest_avoid k
      rw [hform]
      exact hle
    have hbm := tail_o1_bound m a b rest hab hbits_rest hcost_rest havoid1
      hbad_rest hs_rest hf_rest
    have hnum : 38 * 2 ^ 32 + 4 ≤ 844424930131960 + 4 := by norm_num
    have hbm' : 37 + m ≤ 38 * 2 ^ 32 := hbm
    rw [hm_eq]
    unfold TargetBound
    omega
  · -- two ones
    have hform2 := form_of_count_two_ABC hw0bits ho2
    have hlen2 := length_of_count_two_form hw0bits ho2
    have hsumABC : twoA w0 + twoB w0 + twoC w0 ≤ 1 := by omega
    have hA01 : twoA w0 = 0 ∨ twoA w0 = 1 := by omega
    have hB01 : twoB w0 = 0 ∨ twoB w0 = 1 := by omega
    have hC01 : twoC w0 = 0 ∨ twoC w0 = 1 := by omega
    have hw0_forms : w0 = [1,1] ∨ w0 = [0,1,1] ∨ w0 = [1,0,1] ∨ w0 = [1,1,0] := by
      rcases hA01 with hA | hA <;> rcases hB01 with hB | hB <;> rcases hC01 with hC | hC
      · left
        rw [hform2, hA, hB, hC]
        simp [formList]
      · right; right; right
        rw [hform2, hA, hB, hC]
        simp [formList]
      · right; right; left
        rw [hform2, hA, hB, hC]
        simp [formList]
      · omega
      · right; left
        rw [hform2, hA, hB, hC]
        simp [formList]
      · omega
      · omega
      · omega
    rcases hw0_forms with hw11 | hw011 | hw101 | hw110
    · have havoid : ∀ k, ¬ WordLe [1,1] (rest k).word := by
        intro k hle
        apply hrest_avoid k
        rw [hw11]
        exact hle
      have hbm := tail_o11_bound m rest hbits_rest hcost_rest havoid hbad_rest hs_rest hf_rest
      rw [hm_eq]
      unfold TargetBound
      omega
    · have havoid : ∀ k, ¬ WordLe [0,1,1] (rest k).word := by
        intro k hle
        apply hrest_avoid k
        rw [hw011]
        exact hle
      have hbm := tail_011_bound m rest hbits_rest hcost_rest havoid hbad_rest hs_rest hf_rest
      have hnum : 16 + 60 * 2 ^ 37 ≤ 844424930131960 + 4 := by norm_num
      have hbm' : m ≤ 15 + 60 * 2 ^ 37 := hbm
      rw [hm_eq]
      unfold TargetBound
      omega
    · have havoid : ∀ k, ¬ WordLe [1,0,1] (rest k).word := by
        intro k hle
        apply hrest_avoid k
        rw [hw101]
        exact hle
      have hbm := tail_101_bound m rest hbits_rest hcost_rest havoid hbad_rest hs_rest hf_rest
      have hnum : 16 + 60 * 2 ^ 37 ≤ 844424930131960 + 4 := by norm_num
      have hbm' : m ≤ 15 + 60 * 2 ^ 37 := hbm
      rw [hm_eq]
      unfold TargetBound
      omega
    · have havoid : ∀ k, ¬ WordLe [1,1,0] (rest k).word := by
        intro k hle
        apply hrest_avoid k
        rw [hw110]
        exact hle
      have hbm := tail_110_bound m rest hbits_rest hcost_rest havoid hbad_rest hs_rest hf_rest
      have hnum : 16 + 60 * 2 ^ 37 ≤ 844424930131960 + 4 := by norm_num
      have hbm' : m ≤ 15 + 60 * 2 ^ 37 := hbm
      rw [hm_eq]
      unfold TargetBound
      omega

end RootedTree

theorem starPairBound_f022 : StarPairBound (.fork 0 2 2) := by
  intro len seq hb hl h0 h1
  let f : Fin (len - 2) → Fin len := fun i =>
    ⟨i.val + 2, by have := i.isLt; omega⟩
  let tail : Fin (len - 2) → RootedTree := fun i => seq (f i)
  have htail : BudgetBad 6 tail := by
    constructor
    · intro i
      have hi := hb.1 (f i)
      change (seq (f i)).n ≤ 6 + i.val
      change (seq (f i)).n ≤ i.val + 2 + 4 at hi
      omega
    · intro i j hij
      exact hb.2 (f i) (f j) (by
        apply Fin.lt_def.mpr
        change i.val + 2 < j.val + 2
        have h := Fin.lt_def.mp hij
        omega)
  have hs : ∀ i, ¬ Embeds Shape.star3.tree (tail i) := by
    intro i hi
    apply hb.2 ⟨0, by omega⟩ (f i) (by
      apply Fin.lt_def.mpr
      change 0 < i.val + 2
      omega)
    simpa only [tail, Function.comp_apply, h0] using hi
  have hf : ∀ i, ¬ Embeds (Shape.fork 0 2 2).tree (tail i) := by
    intro i hi
    apply hb.2 ⟨1, by omega⟩ (f i) (by
      apply Fin.lt_def.mpr
      change 1 < i.val + 2
      omega)
    simpa only [tail, Function.comp_apply, h1] using hi
  have hbnd := RootedTree.f022_tail_bound (len - 2) tail htail hs hf
  omega

end WeakTree3
