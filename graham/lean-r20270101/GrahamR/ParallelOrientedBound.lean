import GrahamR.ParallelOriented
import GrahamR.ParallelTower


namespace GrahamR.ParallelFinite
open GrahamR
set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000

theorem tower_base_lt (k b : ℕ) : tower k b < tower k (b+1) := by
  induction k with
  | zero => exact Nat.lt_succ_self b
  | succ k ih => exact Nat.pow_lt_pow_right (by decide) ih

theorem tower_one_step (k b : ℕ) (hb : 2 ≤ b) :
    8 * tower (k+2) b ≤ tower (k+2) (b+1) := by
  have hp : 2 ≤ tower k b := hb.trans (tower_ge k b)
  have hp' : 4 ≤ 2 ^ tower k b :=
    (by decide : 4 ≤ 2^2) |>.trans (Nat.pow_le_pow_right (by decide) hp)
  have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show tower k b + 1 ≤ tower k (b+1) from tower_base_lt k b)
  rw [pow_succ] at hh
  have h : tower (k+1) b + 3 ≤ tower (k+1) (b+1) := by
    change 2 ^ tower k b + 3 ≤ 2 ^ tower k (b+1)
    omega
  change 8 * 2^(tower (k+1) b) ≤ 2^(tower (k+1) (b+1))
  calc
    _ = 2^(tower (k+1) b + 3) := by rw [pow_add]; norm_num; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

theorem axis_step_one (m k N b : ℕ) (hk : 2 ≤ k) (hb : 2 ≤ b)
    (hN : N ≤ tower k b) (hA : axisSize m (N*2) ≤ tower k b) :
    axisSize (m+1) N ≤ tower (k+1) (b+1) := by
  have ht : 8 * tower k b ≤ tower k (b+1) := by
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k => exact tower_one_step k b hb
  have hp : 1 ≤ tower k b := (by omega : 1 ≤ b) |>.trans (tower_ge k b)
  have he : 2*(axisSize m (N*2)+N)+1 ≤ tower k (b+1) := by omega
  exact (axis_succ_le m N).trans (Nat.pow_le_pow_right (by decide) he)

theorem axis_two_bound_tight (n : ℕ) (hn : 1 ≤ n) :
    axisSize 2 n ≤ 2^(16*n^2) := by
  have h1 (m : ℕ) : axisSize 1 m = m^2+1 := by simp [axisSize]
  calc
    _ ≤ 2^(2*(axisSize 1 (n*2)+n)+1) := axis_succ_le 1 n
    _ = 2^(8*n^2+2*n+3) := by rw [h1]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)


end GrahamR.ParallelFinite

namespace GrahamR.ParallelFinite
open GrahamR Graham
set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000

private theorem tower_diag (k b : ℕ) : tower k b ≤ tower (k+1) (b+1) :=
  (Nat.le_of_lt Nat.lt_two_pow_self).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_of_lt (tower_base_lt k b)))

private theorem pow_le_tower_two_tight (b : ℕ) : (2:ℕ)^b ≤ tower 2 b :=
  Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_of_lt Nat.lt_two_pow_self)

private theorem axis_two_tower_tight (n b : ℕ) (hn : 1 ≤ n) (hb : 16*n^2 ≤ 2^b) :
    axisSize 2 n ≤ tower 2 b :=
  (axis_two_bound_tight n hn).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb)

attribute [local irreducible] tower axisSize

private theorem dimension_bound_tight (N b : ℕ) (hn : 1 ≤ N) (hb : 121 ≤ b)
    (hbase : 16*(8*N)^2 ≤ 2^b) (hN : 8*N ≤ 2^b) :
    axisSize 5 N + 121 < tower 5 (b+1+1+1+1) := by
  have hb' : 2 ≤ b := by omega
  have hsmall : 8*N ≤ tower 2 b := hN.trans (pow_le_tower_two_tight b)
  have h2 : axisSize 2 (8*N) ≤ tower 2 b :=
    axis_two_tower_tight (8*N) _ ((by decide : 1 ≤ 8*1).trans (Nat.mul_le_mul_left 8 hn)) hbase
  have h3 : axisSize 3 (4*N) ≤ tower 3 (b+1) := by
    apply axis_step_one 2 2 (4*N) b (by decide) hb'
      ((Nat.mul_le_mul_right N (by decide : 4 ≤ 8)).trans hsmall)
    simpa only [show 4*N*2 = 8*N by ring] using h2
  have hs3 : 4*N ≤ tower 3 (b+1) :=
    ((Nat.mul_le_mul_right N (by decide : 4 ≤ 8)).trans hsmall).trans (tower_diag 2 b)
  have h4 : axisSize 4 (2*N) ≤ tower 4 (b+1+1) := by
    apply axis_step_one 3 3 (2*N) (b+1) (by decide) (by omega)
      ((Nat.mul_le_mul_right N (by decide : 2 ≤ 4)).trans hs3)
    simpa only [show 2*N*2 = 4*N by ring] using h3
  have hs4 : 2*N ≤ tower 4 (b+1+1) :=
    ((Nat.mul_le_mul_right N (by decide : 2 ≤ 4)).trans hs3).trans (tower_diag 3 (b+1))
  have h5 : axisSize 5 N ≤ tower 5 (b+1+1+1) :=
    axis_step_one 4 4 N (b+1+1) (by decide) (by omega)
      ((show N ≤ 2*N from Nat.le_mul_of_pos_left N (by decide)).trans hs4)
      (by simpa [Nat.mul_comm] using h4)
  have hg : 121 < tower 5 (b+1+1+1) :=
    (by omega : 121 < b+1+1+1) |>.trans_le (tower_ge 5 _)
  calc
    _ < tower 5 (b+1+1+1) + tower 5 (b+1+1+1) := Nat.add_lt_add_of_le_of_lt h5 hg
    _ = 2 * tower 5 (b+1+1+1) := by ring
    _ ≤ 8 * tower 5 (b+1+1+1) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ tower 5 (b+1+1+1+1) := tower_one_step 3 _ (by omega)

theorem nstar_lt_tower256 (hu : Unsat formula) : Nstar < tower 5 256 := by
  have h := dimension_bound_tight (2^121) 252 (by exact Nat.one_le_pow _ _ (by decide)) (by decide)
    (by native_decide) (by native_decide)
  exact (Nat.sInf_le (forces_pigeon_forbidden hu)).trans_lt h

end GrahamR.ParallelFinite
