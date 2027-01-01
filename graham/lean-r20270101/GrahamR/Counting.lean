import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace GrahamR
open scoped BigOperators

/-- The increment of a binomial coefficient is the preceding coefficient. -/
theorem choose_step (n t : ℕ) :
    (n+1).choose (t+1) = n.choose (t+1) + n.choose t := by
  simpa [Nat.add_comm] using Nat.choose_succ_succ n t

/-- A forward bound for the discrete slope. -/
theorem choose_forward (k d t : ℕ) :
    k.choose (t+1) + d * k.choose t ≤ (k+d).choose (t+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.choose_le_choose t (show k ≤ k+d by omega)
    rw [show k + (d+1) = (k+d)+1 by omega, choose_step]
    rw [Nat.succ_mul]
    omega

/-- The slope over an interval is at most its final slope. -/
theorem choose_backward (a d t : ℕ) :
    (a+d).choose (t+1) ≤ a.choose (t+1) + d * (a+d).choose t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ := Nat.choose_le_choose t (show a+d ≤ (a+d)+1 by omega)
    have h₂ := Nat.choose_le_choose t (show a ≤ (a+d)+1 by omega)
    rw [show a + (d+1) = (a+d)+1 by omega, choose_step, Nat.succ_mul]
    -- The last increment is bounded by the new slope.
    calc
      _ ≤ (a.choose (t+1) + d * (a+d).choose t) + (a+d).choose t :=
        Nat.add_le_add_right ih _
      _ ≤ _ := by
        have hh := Nat.mul_le_mul_left d h₁
        omega

/-- A supporting line to the discrete convex function n ↦ choose n (t+1).
    Written without subtraction so that it is valid in the naturals. -/
theorem choose_tangent (a k t : ℕ) :
    k.choose (t+1) + a * k.choose t ≤
      a.choose (t+1) + k * k.choose t := by
  by_cases h : k ≤ a
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hh := choose_forward k d t
    simp only [Nat.add_mul] at *
    omega
  · have h' : a ≤ k := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h'
    subst k
    have hh := choose_backward a d t
    rw [Nat.add_mul]
    omega

/-- Double counting row/column incidences of t-element subsets. -/
theorem slice_double_count {H N t D : ℕ} (P : Fin H → Fin N → Prop)
    [DecidableRel P]
    (h : ∀ s : Finset (Fin N), s.card = t →
      (Finset.univ.filter fun x => ∀ i ∈ s, P x i).card ≤ D^(t.choose 2)) :
    (∑ x : Fin H, ((Finset.univ.filter (P x)).card).choose t) ≤
      N.choose t * D^(t.choose 2) := by
  classical
  let U := (Finset.univ : Finset (Fin N)).powersetCard t
  have he (x : Fin H) : (Finset.univ.filter (P x)).card.choose t =
      (U.filter fun s => ∀ i ∈ s, P x i).card := by
    rw [← Finset.card_powersetCard]
    congr 1
    ext s
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ,
      true_and, U]
    simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  calc
    _ = ∑ x : Fin H, (U.filter fun s => ∀ i ∈ s, P x i).card := by simp_rw [he]
    _ = ∑ s ∈ U, (Finset.univ.filter fun x => ∀ i ∈ s, P x i).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _s ∈ U, D^(t.choose 2) := by
      apply Finset.sum_le_sum
      intro s hs
      exact h s (Finset.mem_powersetCard.mp hs).2
    _ = _ := by simp [U]

/-- Exact integer occupancy bound used by the budget certificate. -/
theorem occupancy_tangent {H t k B : ℕ} (a : Fin H → ℕ)
    (hc : (∑ i, (a i).choose (t+1)) ≤ B) :
    H * k.choose (t+1) + (∑ i, a i) * k.choose t ≤
      B + H * k * k.choose t := by
  have hh : (∑ i : Fin H, (k.choose (t+1) + a i * k.choose t)) ≤
      ∑ i : Fin H, ((a i).choose (t+1) + k * k.choose t) := by
    exact Finset.sum_le_sum (fun i _ => choose_tangent (a i) k t)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at hh
  calc
    _ ≤ (∑ i : Fin H, (a i).choose (t+1)) + H * k * k.choose t := by
      simpa [mul_assoc] using hh
    _ ≤ _ := Nat.add_le_add_right hc _

/-- Density form, with truncated subtraction justified by k ≥ t. -/
theorem occupancy_density {H t k B : ℕ} (a : Fin H → ℕ)
    (hc : (∑ i, (a i).choose (t+1)) ≤ B) :
    (∑ i, a i) * k.choose t ≤
      B + H * (k * k.choose t - k.choose (t+1)) := by
  have hh := occupancy_tangent (k := k) a hc
  have hk : k.choose (t+1) ≤ k * k.choose t := calc
    _ ≤ k.choose (t+1) * (t+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = k.choose t * (k-t) := Nat.choose_succ_right_eq k t
    _ ≤ k.choose t * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = _ := Nat.mul_comm _ _
  have hh' : H * k.choose (t+1) + (∑ i, a i) * k.choose t ≤
      B + H * (k * k.choose t) := by simpa [mul_assoc] using hh
  have hk' := Nat.mul_le_mul_left H hk
  rw [Nat.mul_sub_left_distrib]
  omega

end GrahamR
