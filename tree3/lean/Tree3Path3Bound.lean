import Tree3Path3Tail

/-! The first P4 opening bound. -/
set_option maxHeartbeats 10000000
namespace WeakTree3
namespace Path3Case

theorem firstBound_path3 : FirstBound (.path 3) := by
  intro len seq hb hl h0
  by_cases hlen2 : 2 ≤ len
  · classical
    let idx1 : Fin len := ⟨1, by omega⟩
    have hT1n : (seq idx1).n ≤ 5 := by
      have := hb.1 idx1
      change (seq idx1).n ≤ idx1.val + 4 at this
      omega
    have hno1 : ¬ Embeds (Shape.path 3).tree (seq idx1) := by
      intro he
      have hlt : (⟨0, hl⟩ : Fin len) < idx1 := by
        change (0:Nat) < 1
        omega
      exact hb.2 ⟨0, hl⟩ idx1 hlt (by rw [h0]; exact he)
    have hexp := second_expansion (seq idx1) hT1n hno1
    have finish : ∀ (S : RootedTree), S.n = 5 → ¬ Embeds (Shape.path 3).tree S →
        Embeds (seq idx1) S →
        (∀ {m : Nat} (tail : Fin m → RootedTree), BudgetBad 6 tail →
          (∀ i, ¬ Embeds (Shape.path 3).tree (tail i)) →
          (∀ i, ¬ Embeds S (tail i)) →
          6 + m ≤ TargetBound + 4) →
        len ≤ TargetBound := by
      intro S hS5 hSnoP4 hEmb hTailBound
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
          exact hSnoP4
      let f : Fin (len - 2) → Fin len := fun k =>
        ⟨k.val + 2, by have := k.isLt; omega⟩
      let tail : Fin (len - 2) → RootedTree := fun k => seq' (f k)
      have hf_ne1 : ∀ k, f k ≠ idx1 := by
        intro k h
        have := congrArg Fin.val h
        change k.val + 2 = 1 at this
        omega
      have hf_ne0 : ∀ k, (⟨0, hl⟩ : Fin len) ≠ f k := by
        intro k h
        have := congrArg Fin.val h
        change 0 = k.val + 2 at this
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
      have htail_p4 : ∀ i, ¬ Embeds (Shape.path 3).tree (tail i) := by
        intro i he
        have hseq : seq' (f i) = seq (f i) := by
          simp [seq', replaceAt, hf_ne1 i]
        have hlt : (⟨0, hl⟩ : Fin len) < f i := by
          change (0:Nat) < i.val + 2
          omega
        have he' : Embeds (seq ⟨0, hl⟩) (seq (f i)) := by
          rw [h0]
          exact he
        -- compare in the original sequence
        exact hb.2 ⟨0, hl⟩ (f i) hlt (by simpa [hseq] using he')
      have htail_S : ∀ i, ¬ Embeds S (tail i) := by
        intro i he
        have hlt : idx1 < f i := by
          change (1:Nat) < i.val + 2
          omega
        have h1eq : seq' idx1 = S := by
          simp [seq', replaceAt]
        have hseq : seq' (f i) = seq (f i) := by
          simp [seq', replaceAt, hf_ne1 i]
        have he' : Embeds (seq' idx1) (seq' (f i)) := by
          rw [h1eq]
          simpa [hseq, tail] using he
        exact hb'.2 idx1 (f i) hlt he'
      have ht := hTailBound tail htail_bad htail_p4 htail_S
      omega
    rcases hexp with hA | hB | hC | hD | hE
    · exact finish canonA rfl canonA_noP4 hA
        (fun tail hb hp hq => tail_bound_A tail hb hp hq)
    · exact finish canonB rfl canonB_noP4 hB
        (fun tail hb hp hq => tail_bound_B tail hb hp hq)
    · exact finish canonC rfl canonC_noP4 hC
        (fun tail hb hp hq => tail_bound_C tail hb hp hq)
    · exact finish canonD rfl canonD_noP4 hD
        (fun tail hb hp hq => tail_bound_D tail hb hp hq)
    · exact finish canonE rfl canonE_noP4 hE
        (fun tail hb hp hq => tail_bound_E tail hb hp hq)
  · unfold TargetBound
    omega

end Path3Case
end WeakTree3
