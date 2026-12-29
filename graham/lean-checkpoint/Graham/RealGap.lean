import Graham.Geometry

noncomputable section
namespace Graham

theorem tower_cast (k n : ℕ) : (tower k n : ℝ) = realTower k (n : ℝ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (↑(2 ^ tower k n : ℕ) : ℝ) = (2 : ℝ) ^ realTower k ↑n
    rw [Nat.cast_pow, ← Real.rpow_natCast, ih]
    norm_num

theorem integer_real_gap : (34952 : ℕ)^100 < 2^1510 := by
  native_decide

theorem tower_real_gap : (tower 3 34952 : ℝ) < realTower 4 (151/10) := by
  have h : (34952 : ℝ)^ (100 : ℝ) < (2 : ℝ)^ (1510 : ℝ) := by
    have hn : (34952 : ℝ)^ (100 : ℕ) < (2 : ℝ)^ (1510 : ℕ) := by
      exact_mod_cast integer_real_gap
    exact_mod_cast hn
  have hh := Real.rpow_lt_rpow (by positivity : 0 ≤ (34952 : ℝ)^(100 : ℝ))
    h (by norm_num : (0 : ℝ) < 1/100)
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hh
  norm_num at hh
  have hbase : (34952 : ℝ) < (2 : ℝ) ^ (151/10 : ℝ) := by
    convert hh using 1 <;> norm_num
  rw [tower_cast]
  change realTower 3 (34952 : ℝ) < realTower 4 (151/10)
  change (2 : ℝ)^((2 : ℝ)^((2 : ℝ)^(34952 : ℝ))) <
    (2 : ℝ)^((2 : ℝ)^((2 : ℝ)^((2 : ℝ)^(151/10 : ℝ))))
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hbase))

end Graham
