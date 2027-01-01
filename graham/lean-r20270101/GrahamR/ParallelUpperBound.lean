import GrahamR.ParallelCertified
import GrahamR.ParallelForces
import GrahamR.ParallelTower

namespace GrahamR.ParallelFinite
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
attribute [local irreducible] axisSize

/-- An unconditional upper bound for the two-colour geometric rectangle
    problem, with the finite LRAT certificate checked in ParallelCertified. -/
theorem nstar_le_tower : Nstar ≤ tower 5 2112 :=
  (nstar_of_parallel formula_unsat).trans axis_size_bound

theorem tower_strict (k : ℕ) : StrictMono (tower k) := by
  induction k with
  | zero =>
    intro a b hab
    exact hab
  | succ k ih =>
    intro a b hab
    change 2 ^ tower k a < 2 ^ tower k b
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (ih hab)

theorem tower_comp (k l b : ℕ) : tower k (tower l b) = tower (k+l) b := by
  induction k with
  | zero => simp only [Nat.zero_add, tower]
  | succ k ih =>
    rw [Nat.succ_add]
    change 2 ^ tower k (tower l b) = 2 ^ tower (k+l) b
    rw [ih]

theorem nstar_lt_tetration9 : Nstar < tower 9 1 := by
  have h : 2112 < tower 4 1 := by
    change 2112 < 65536
    decide
  have hh := tower_strict 5 h
  rw [tower_comp] at hh
  exact nstar_le_tower.trans_lt hh

theorem nstar_lt_tetration16 : Nstar < tower 16 1 := by
  have hm : Monotone (fun k => tower k 1) := by
    apply monotone_nat_of_le_succ
    intro k
    change tower k 1 ≤ 2 ^ tower k 1
    exact Nat.le_of_lt Nat.lt_two_pow_self
  exact nstar_lt_tetration9.trans_le (hm (by decide : 9 ≤ 16))

#print axioms nstar_le_tower
#print axioms nstar_lt_tetration9

end GrahamR.ParallelFinite
