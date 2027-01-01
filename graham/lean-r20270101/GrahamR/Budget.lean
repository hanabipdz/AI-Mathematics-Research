import GrahamR.Counting
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GrahamR
open scoped BigOperators

/-- Efficient evaluation of binomial coefficients, recursing on the small index. -/
def fastChoose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

structure BudgetRow where
  t : ℕ
  d : ℕ
  b : ℕ
  k : ℕ
  c : ℕ
  m : ℕ
  deriving Repr, DecidableEq, Inhabited

def scale : ℕ := 2^128

/-- The certificate for one row of the integer occupancy budget. -/
def RowOK (p : ℕ) (r : BudgetRow) : Prop :=
  2 ≤ r.t ∧ r.b ≤ p ∧ r.t ≤ 2^r.b ∧ r.t-1 ≤ r.k ∧ r.k < 2^r.b ∧
    scale * (fastChoose (2^r.b) r.t * r.d^(r.t.choose 2) +
      2^(p-r.b) * (r.k * fastChoose r.k (r.t-1) - fastChoose r.k r.t)) ≤
      r.c * 2^p * fastChoose r.k (r.t-1)

instance (p : ℕ) (r : BudgetRow) : Decidable (RowOK p r) := by
  unfold RowOK
  infer_instance

/-- A checked row bounds the total number of incidences in its grid. -/
theorem row_density {p : ℕ} {r : BudgetRow} (hr : RowOK p r)
    (a : Fin (2^(p-r.b)) → ℕ)
    (ha : (∑ x, (a x).choose r.t) ≤
      (2^r.b).choose r.t * r.d^(r.t.choose 2)) :
    (∑ x, a x) * scale ≤ r.c * 2^p := by
  rcases hr with ⟨ht,hbp,htm,htk,hkm,hnum⟩
  simp only [fastChoose_eq] at hnum
  have ht' : r.t-1+1 = r.t := by omega
  have ha' : (∑ x, (a x).choose (r.t-1+1)) ≤
      (2^r.b).choose r.t * r.d^(r.t.choose 2) := by simpa only [ht'] using ha
  have hh := occupancy_density (k := r.k) (t := r.t-1) a ha'
  rw [ht'] at hh
  have hd : 0 < r.k.choose (r.t-1) := Nat.choose_pos htk
  have hle : ((∑ x, a x) * scale) * r.k.choose (r.t-1) ≤
      (r.c * 2^p) * r.k.choose (r.t-1) := calc
    _ = scale * ((∑ x, a x) * r.k.choose (r.t-1)) := by ring
    _ ≤ scale * ((2^r.b).choose r.t * r.d^(r.t.choose 2) +
          2^(p-r.b) * (r.k * r.k.choose (r.t-1) - r.k.choose r.t)) :=
      Nat.mul_le_mul_left _ hh
    _ ≤ _ := hnum
  exact Nat.le_of_mul_le_mul_right hle hd

/-- Weighted union bound, separated from the geometric construction of the incidences. -/
theorem weighted_cover_impossible {X G : Type*} [Fintype X] [Fintype G]
    (p L K S : ℕ) (hX : Fintype.card X = 2^p)
    (bad : X → Prop) [DecidablePred bad] (hit : X → G → ℕ)
    (cost : G → ℕ)
    (hbad : (Finset.univ.filter bad).card ≤ K)
    (hcover : ∀ x, L ≤ (if bad x then L else 0) + ∑ g, hit x g)
    (hcost : ∀ g, S * (∑ x, hit x g) ≤ 2^p * cost g)
    (hbudget : K * L * S + 2^p * (∑ g, cost g) < 2^p * L * S) : False := by
  classical
  have h₁ : Fintype.card X * L ≤
      (Finset.univ.filter bad).card * L + ∑ g, ∑ x, hit x g := calc
    _ = ∑ _x : X, L := by simp
    _ ≤ ∑ x : X, ((if bad x then L else 0) + ∑ g, hit x g) :=
      Finset.sum_le_sum (fun x _ => hcover x)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h₂ : S * (∑ g, ∑ x, hit x g) ≤ 2^p * (∑ g, cost g) := by
    simpa only [Finset.mul_sum] using Finset.sum_le_sum (fun g _ => hcost g)
  have h₃ := Nat.mul_le_mul_right (L*S) hbad
  have h₄ := Nat.mul_le_mul_left S h₁
  rw [hX] at h₄
  nlinarith only [h₂, h₃, h₄, hbudget]

end GrahamR
