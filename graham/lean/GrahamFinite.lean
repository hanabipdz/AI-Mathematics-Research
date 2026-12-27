import GrahamArithmetic

/-! Finite-model arithmetic constants from the independent audit. -/
namespace Graham

/-- Number of unsigned nonzero direction vectors in dimension `d` for the
three dimensions used in the note. -/
theorem direction_counts :
    (3 ^ 3 - 1) / 2 = 13 ∧
    (3 ^ 4 - 1) / 2 = 40 ∧
    (3 ^ 5 - 1) / 2 = 121 := by
  decide

/-- Variable counts in the finite two-slice models. -/
theorem model_variable_counts :
    121 + 16 * 27 = 553 ∧
    121 + (16 - 3) * 27 = 472 ∧
    121 + 64 * 9 = 697 := by
  decide

/-- Distinct clause counts reconstructed by the audit. -/
theorem model_clause_counts :
    4728 + 162 + 5 = 4895 ∧
    5484 + 126 + 5 = 5615 := by
  decide

/-- Numerical consistency of the Section 3 table with `M`. -/
theorem M_from_table :
    1 + 2 * (2 * 3163072 + 704) + 8 * 1045448 = M := by
  decide

/-- Arithmetic conclusions of the independent audit. -/
theorem audited_arithmetic_conclusions :
    E 4 65536 = tower2 8 ∧
    tower2 7 < E 4 126 ∧
    E 4 126 < E 4 65536 ∧
    Urecord < 2 ^ 154 ∧
    dmax * Hmax > Kbound ∧
    2 * pThree + 6 = 77732456239072438927111817837954591572 ∧
    2 * pThree + 6 < 2 ^ 126 ∧
    Zval 179 4 4 ≤ E 4 364 ∧
    Zval pThree 3 3 < E 4 126 := by
  refine ⟨E4_65536_eq_tower2_8, tower2_7_lt_E4_126,
    E4_126_lt_E4_65536, Urecord_lt_two_pow_154, dmax_mul_Hmax_gt_K,
    two_pThree_add_six_eq, two_pThree_add_six_lt,
    fourTail_arithmetic_bound, threeTail_arithmetic_lt⟩

end Graham
