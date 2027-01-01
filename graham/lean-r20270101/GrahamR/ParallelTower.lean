import GrahamR.ParallelSelection

namespace GrahamR.ParallelFinite
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem axis_succ_le (m N : ℕ) :
    axisSize (m+1) N ≤ 2^(2*(axisSize m (N*2)+N)+1) := by
  let A := axisSize m (N*2)
  have hN : N ≤ 2^N := Nat.le_of_lt Nat.lt_two_pow_self
  have hmul : N * 2^A ≤ 2^(A+N) := by
    rw [pow_add, Nat.mul_comm (2^A) (2^N)]
    exact Nat.mul_le_mul_right _ hN
  have hs : (N*2^A)^2 ≤ 2^(2*(A+N)) := calc
    _ ≤ (2^(A+N))^2 := Nat.pow_le_pow_left hmul _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  have ha : A+1 ≤ 2^(2*(A+N)) :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
  change A + ((N*2^A)^2+1) ≤ 2^(2*(A+N)+1)
  have he : 2^(2*(A+N)+1) = 2^(2*(A+N))*2 := pow_succ _ _
  rw [he]
  omega

theorem tower_three (k b : ℕ) : 8 * tower (k+1) b ≤ tower (k+1) (b+3) := by
  induction k with
  | zero =>
    change 8 * 2^b ≤ 2^(b+3)
    rw [pow_add]
    norm_num
    omega
  | succ k ih =>
    have hp : 1 ≤ tower (k+1) b := by
      change 1 ≤ 2 ^ tower k b
      exact Nat.one_le_pow _ _ (by decide)
    have hh : tower (k+1) b + 3 ≤ tower (k+1) (b+3) := by omega
    change 8 * 2^(tower (k+1) b) ≤ 2^(tower (k+1) (b+3))
    calc
      _ = 2^(tower (k+1) b + 3) := by rw [pow_add]; norm_num; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hh

theorem tower_pos_succ (k b : ℕ) : 1 ≤ tower (k+1) b := by
  change 1 ≤ 2 ^ tower k b
  exact Nat.one_le_pow _ _ (by decide)

theorem axis_step_tower (m k N b : ℕ) (hk : 1 ≤ k) (hN : N ≤ tower k b)
    (hA : axisSize m (N*2) ≤ tower k b) :
    axisSize (m+1) N ≤ tower (k+1) (b+3) := by
  have hp : 1 ≤ tower k b := by
    cases k with
    | zero => omega
    | succ k => exact tower_pos_succ k b
  have ht : 8 * tower k b ≤ tower k (b+3) := by
    cases k with
    | zero => omega
    | succ k => exact tower_three k b
  have he : 2*(axisSize m (N*2)+N)+1 ≤ tower k (b+3) := by omega
  exact (axis_succ_le m N).trans (Nat.pow_le_pow_right (by decide) he)

theorem tower_ge (k b : ℕ) : b ≤ tower k b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (Nat.le_of_lt Nat.lt_two_pow_self)

attribute [local irreducible] axisSize tower

theorem axis_size_bound : axisSize 6 1 ≤ tower 5 2112 := by
  have h1 : axisSize 1 32 = 1025 := by
    unfold axisSize
    native_decide
  have h2 : axisSize 2 16 ≤ tower 1 2100 := by
    calc
      _ ≤ 2^(2*(axisSize 1 (16*2)+16)+1) := axis_succ_le 1 16
      _ = 2^2083 := by rw [show axisSize 1 (16*2) = 1025 from h1]
      _ ≤ 2^2100 := Nat.pow_le_pow_right (by decide) (by decide : 2083 ≤ 2100)
      _ = tower 1 2100 := by simp only [tower]
  have hb1 : 8 ≤ tower 1 2100 := (by decide : 8 ≤ 2100) |>.trans (tower_ge _ _)
  have h3 : axisSize 3 8 ≤ tower 2 2103 := axis_step_tower 2 1 8 2100 (by decide) hb1 h2
  have hb2 : 4 ≤ tower 2 2103 := (by decide : 4 ≤ 2103) |>.trans (tower_ge _ _)
  have h4 : axisSize 4 4 ≤ tower 3 2106 := axis_step_tower 3 2 4 2103 (by decide) hb2 h3
  have hb3 : 2 ≤ tower 3 2106 := (by decide : 2 ≤ 2106) |>.trans (tower_ge _ _)
  have h5 : axisSize 5 2 ≤ tower 4 2109 := axis_step_tower 4 3 2 2106 (by decide) hb3 h4
  have hb4 : 1 ≤ tower 4 2109 := (by decide : 1 ≤ 2109) |>.trans (tower_ge _ _)
  exact axis_step_tower 5 4 1 2109 (by decide) hb4 h5

end GrahamR.ParallelFinite
