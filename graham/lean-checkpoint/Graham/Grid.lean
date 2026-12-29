import Mathlib
noncomputable section
open scoped BigOperators
namespace Graham

theorem grid_rectangle {L K : ℕ} (hK : 0 < K)
    (hL : L = 4 * K^2) (f : Fin L → Fin L → Fin K) :
    ∃ a b c d, a ≠ b ∧ c ≠ d ∧
      f a c = f a d ∧ f a c = f b c ∧ f a c = f b d := by
  classical
  by_contra hn
  have huniq (a b : Fin L) (hab : a ≠ b) (k : Fin K) :
      (Finset.univ.filter fun c => f a c = k ∧ f b c = k).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro c hc d hd
    obtain ⟨_,hac,hbc⟩ := Finset.mem_filter.mp hc
    obtain ⟨_,had,hbd⟩ := Finset.mem_filter.mp hd
    by_contra hcd
    exact hn ⟨a,b,c,d,hab,hcd,hac.trans had.symm,hac.trans hbc.symm,hac.trans hbd.symm⟩
  let g (a c : Fin L) (k : Fin K) : ℝ := if f a c = k then 1 else 0
  let m (c : Fin L) (k : Fin K) : ℝ := ∑ a, g a c k
  have hsum (c : Fin L) : (∑ k, m c k) = L := by
    dsimp [m]
    rw [Finset.sum_comm]
    simp [g]
  have hlo (c : Fin L) : (L : ℝ)^2 ≤ (K : ℝ) * ∑ k, (m c k)^2 := by
    have hh := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K)))
      (f := m c)
    simpa [hsum] using hh
  have hpair (a b : Fin L) (k : Fin K) :
      (∑ c, g a c k * g b c k) ≤ (if a = b then (L : ℝ) else 0) + 1 := by
    have he (c : Fin L) : g a c k * g b c k =
        (if f a c = k ∧ f b c = k then 1 else 0 : ℝ) := by
      by_cases ha : f a c = k <;> by_cases hb : f b c = k <;> simp [g, ha, hb]
    simp_rw [he]
    rw [Finset.sum_boole]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      have hh := Finset.card_filter_le (s := (Finset.univ : Finset (Fin L)))
        (p := fun c => f b c = k ∧ f b c = k)
      simp only [Finset.card_univ, Fintype.card_fin] at hh
      have hh' : ((Finset.univ.filter fun c => f b c = k ∧ f b c = k).card : ℝ) ≤ L := by exact_mod_cast hh
      linarith
    · simp only [hab, ↓reduceIte, zero_add]
      exact_mod_cast huniq a b hab k
  have htotal : (∑ c, ∑ k, (m c k)^2) =
      ∑ a : Fin L, ∑ b : Fin L, ∑ k : Fin K, ∑ c : Fin L, g a c k * g b c k := by
    simp only [m, pow_two, Finset.sum_mul_sum]
    calc
      _ = ∑ c : Fin L, ∑ a : Fin L, ∑ b : Fin L, ∑ k : Fin K,
          g a c k * g b c k := by
            apply Finset.sum_congr rfl
            intro c hc
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.sum_comm]
      _ = _ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro b hb
            rw [Finset.sum_comm]
  have hupper : (∑ c, ∑ k, (m c k)^2) ≤ 2 * (K : ℝ) * (L : ℝ)^2 := by
    rw [htotal]
    calc
      _ ≤ ∑ a : Fin L, ∑ b : Fin L, ∑ _k : Fin K,
          ((if a = b then (L : ℝ) else 0) + 1) := by
            apply Finset.sum_le_sum; intro a ha
            apply Finset.sum_le_sum; intro b hb
            apply Finset.sum_le_sum; intro k hk
            exact hpair a b k
      _ = _ := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, pow_two]
            ring
  have hlower : (L : ℝ) * (L : ℝ)^2 ≤ (K : ℝ) * (∑ c, ∑ k, (m c k)^2) := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L)))
      (fun c _ => hlo c)
    simpa [← Finset.mul_sum] using hh
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have hL' : (L : ℝ) = 4 * (K : ℝ)^2 := by exact_mod_cast hL
  have hmult := mul_le_mul_of_nonneg_left hupper (le_of_lt hK')
  have hLp : 0 < (L : ℝ) := by rw [hL']; positivity
  nlinarith [sq_pos_of_pos hLp]

end Graham
