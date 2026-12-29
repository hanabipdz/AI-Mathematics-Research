import Mathlib

noncomputable section
open scoped BigOperators
namespace Graham

theorem shifted_power_bound {N M t E : ℕ} (ht : 0 < t) (a : Fin N → ℕ)
    (hc : (∑ i, (a i).choose t) ≤ M.choose t * E) :
    (∑ i, (a i + 1 - t))^t ≤ N^(t-1) * M^t * E := by
  classical
  let d (i : Fin N) := a i + 1 - t
  have hp : (∑ i, d i)^t ≤ N^(t-1) * ∑ i, (d i)^t := by
    cases t with
    | zero => omega
    | succ t =>
      have hh := pow_sum_le_card_mul_sum_pow
        (s := (Finset.univ : Finset (Fin N))) (f := fun i => (d i : ℚ))
        (by intro i hi; positivity) t
      have hh' : (∑ i, d i)^(t+1) ≤ N^t * ∑ i, (d i)^(t+1) := by
        simpa only [Finset.card_univ, Fintype.card_fin] using (show
          (∑ i, d i)^(t+1) ≤ (Finset.univ : Finset (Fin N)).card^t * ∑ i, (d i)^(t+1) by
            exact_mod_cast hh)
      simpa using hh'
  have hd : (∑ i, (d i)^t) ≤ M^t * E := calc
    _ ≤ ∑ i, t.factorial * (a i).choose t := by
      apply Finset.sum_le_sum
      intro i hi
      simpa [d, Nat.descFactorial_eq_factorial_mul_choose] using
        (Nat.pow_sub_le_descFactorial (a i) t)
    _ = t.factorial * ∑ i, (a i).choose t := by rw [Finset.mul_sum]
    _ ≤ t.factorial * (M.choose t * E) := Nat.mul_le_mul_left _ hc
    _ ≤ M^t * E := by
      rw [← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_right E (Nat.descFactorial_le_pow M t)
  exact hp.trans (by
    simpa [mul_assoc] using Nat.mul_le_mul_left (N^(t-1)) hd)

theorem occupancy_estimate {N M t E S R : ℕ} (ht : 0 < t) (a : Fin N → ℕ)
    (hc : (∑ i, (a i).choose t) ≤ M.choose t * E)
    (hr : S^t * E ≤ R^t * N) :
    S * (∑ i, a i) ≤ S * N * (t-1) + N * M * R := by
  classical
  let Z := ∑ i, (a i + 1 - t)
  have hz : Z^t ≤ N^(t-1) * M^t * E := shifted_power_bound ht a hc
  have hh : (S * Z)^t ≤ (N*M*R)^t := calc
    _ = S^t * Z^t := mul_pow _ _ _
    _ ≤ S^t * (N^(t-1) * M^t * E) := Nat.mul_le_mul_left _ hz
    _ = (N^(t-1)*M^t) * (S^t * E) := by ring
    _ ≤ (N^(t-1)*M^t) * (R^t*N) := Nat.mul_le_mul_left _ hr
    _ = (N*M*R)^t := by
      have he : N^(t-1) * N = N^t := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ t)]
      rw [mul_pow, mul_pow]
      calc
        _ = (N^(t-1)*N) * M^t * R^t := by ring
        _ = _ := by rw [he]
  have hs : S * Z ≤ N*M*R := (Nat.pow_le_pow_iff_left (by omega : t ≠ 0)).mp hh
  have ha : (∑ i, a i) ≤ N*(t-1)+Z := calc
    _ ≤ ∑ i, ((t-1) + (a i + 1 - t)) := by
      apply Finset.sum_le_sum
      intro i hi
      omega
    _ = _ := by simp [Z, Finset.sum_add_distrib]
  calc
    _ ≤ S * (N*(t-1)+Z) := Nat.mul_le_mul_left _ ha
    _ = S*N*(t-1) + S*Z := by ring
    _ ≤ _ := Nat.add_le_add_left hs _

end Graham
