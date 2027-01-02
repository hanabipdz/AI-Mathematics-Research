import GrahamR.Budget
namespace GrahamR.Compact
open scoped BigOperators
def scale : ℕ := 2^25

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


end GrahamR.Compact
