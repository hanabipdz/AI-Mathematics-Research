import Tree3F022Bound

set_option maxHeartbeats 4000000
namespace WeakTree3
namespace RootedTree

theorem arith101_cancel_A {z0 w0 Au Av : Nat}
    (h : z0 + w0 + Au = z0 + w0 + Av) : Au = Av := by omega

theorem arith101_cancel_B {z0 w0 Cu Cv : Nat}
    (h : z0 + w0 + (z0 - 1) + Cu = z0 + w0 + (z0 - 1) + Cv) : Cu = Cv := by omega

theorem arith101_succ_eq {Au Av z0 : Nat} (hu : Au + 1 = z0) (hv : Av + 1 = z0) :
    Au = Av := by omega

theorem arith101_le_of_eq_add {z0 w0 a b : Nat} (h : z0 + w0 + a = z0 + w0 + b) :
    a ≤ b := by omega

theorem zero_le_zero : (0 : Nat) ≤ 0 := le_rfl

theorem tag101_reflect_two_two {z0 w0 : Nat} {u v : List Nat}
    (hbu : ∀ x ∈ u, x = 0 ∨ x = 1) (hbv : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hu2 : u.count 1 = 2) (hv2 : v.count 1 = 2)
    (havu101 : ¬ WordLe [1,0,1] u) (havv101 : ¬ WordLe [1,0,1] v)
    (havuFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) u)
    (havvFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v)
    (htag : tag101 z0 w0 u = tag101 z0 w0 v)
    (hlev : level101 z0 w0 u ≤ level101 z0 w0 v) :
    WordLe u v := by
  classical
  let Au := twoA u
  let Bu := twoB u
  let Cu := twoC u
  let Av := twoA v
  let Bv := twoB v
  let Cv := twoC v
  have hBu0 : Bu = 0 := by
    dsimp [Bu]; exact twoB_eq_zero_of_avoid101 hbu hu2 havu101
  have hBv0 : Bv = 0 := by
    dsimp [Bv]; exact twoB_eq_zero_of_avoid101 hbv hv2 havv101
  have hcovu := cover101_two hbu hu2 havu101 havuFirst
  have hcovv := cover101_two hbv hv2 havv101 havvFirst
  have htuA : Au + 2 ≤ z0 → tag101 z0 w0 u = z0 + w0 + Au := by
    intro hA; rw [tag101_two_eq hu2, if_pos hA]
  have htuB : ¬ Au + 2 ≤ z0 → Cu + 2 ≤ w0 →
      tag101 z0 w0 u = z0 + w0 + (z0 - 1) + Cu := by
    intro hA hC; rw [tag101_two_eq hu2, if_neg hA, if_pos hC]
  have htuC : ¬ Au + 2 ≤ z0 → ¬ Cu + 2 ≤ w0 →
      tag101 z0 w0 u = z0 + w0 + (z0 - 1) + (w0 - 1) := by
    intro hA hC; rw [tag101_two_eq hu2, if_neg hA, if_neg hC]
  have htvA : Av + 2 ≤ z0 → tag101 z0 w0 v = z0 + w0 + Av := by
    intro hA; rw [tag101_two_eq hv2, if_pos hA]
  have htvB : ¬ Av + 2 ≤ z0 → Cv + 2 ≤ w0 →
      tag101 z0 w0 v = z0 + w0 + (z0 - 1) + Cv := by
    intro hA hC; rw [tag101_two_eq hv2, if_neg hA, if_pos hC]
  have htvC : ¬ Av + 2 ≤ z0 → ¬ Cv + 2 ≤ w0 →
      tag101 z0 w0 v = z0 + w0 + (z0 - 1) + (w0 - 1) := by
    intro hA hC; rw [tag101_two_eq hv2, if_neg hA, if_neg hC]
  have hluA : Au + 2 ≤ z0 → level101 z0 w0 u = Cu := by
    intro hA; rw [level101_two_eq hu2, if_pos hA]
  have hluB : ¬ Au + 2 ≤ z0 → Cu + 2 ≤ w0 → level101 z0 w0 u = Au := by
    intro hA hC; rw [level101_two_eq hu2, if_neg hA, if_pos hC]
  have hluC : ¬ Au + 2 ≤ z0 → ¬ Cu + 2 ≤ w0 → level101 z0 w0 u = Cu := by
    intro hA hC; rw [level101_two_eq hu2, if_neg hA, if_neg hC]
  have hlvA : Av + 2 ≤ z0 → level101 z0 w0 v = Cv := by
    intro hA; rw [level101_two_eq hv2, if_pos hA]
  have hlvB : ¬ Av + 2 ≤ z0 → Cv + 2 ≤ w0 → level101 z0 w0 v = Av := by
    intro hA hC; rw [level101_two_eq hv2, if_neg hA, if_pos hC]
  have hlvC : ¬ Av + 2 ≤ z0 → ¬ Cv + 2 ≤ w0 → level101 z0 w0 v = Cv := by
    intro hA hC; rw [level101_two_eq hv2, if_neg hA, if_neg hC]
  have hexceptU : ¬ Au + 2 ≤ z0 → ¬ Cu + 2 ≤ w0 → Au + 1 = z0 := by
    intro hA hC
    rcases hcovu with h | h | h
    · exact False.elim (hA h)
    · exact False.elim (hC h)
    · exact h.1
  have hexceptV : ¬ Av + 2 ≤ z0 → ¬ Cv + 2 ≤ w0 → Av + 1 = z0 := by
    intro hA hC
    rcases hcovv with h | h | h
    · exact False.elim (hA h)
    · exact False.elim (hC h)
    · exact h.1
  have hBu_le : Au ≤ Av → Bu ≤ Bv := by
    intro _
    rw [hBu0, hBv0]
  by_cases huA : Au + 2 ≤ z0
  · by_cases hvA : Av + 2 ≤ z0
    · rw [htuA huA, htvA hvA] at htag
      rw [hluA huA, hlvA hvA] at hlev
      have hAu_le : Au ≤ Av := arith101_le_of_eq_add htag
      exact wordLe_of_two_coord hbu hbv hu2 hv2 hAu_le (hBu_le hAu_le) hlev
    · by_cases hvC : Cv + 2 ≤ w0
      · rw [htuA huA, htvB hvA hvC] at htag
        exact False.elim ((arith101_A_B z0 w0 Au Cv huA hvC) htag)
      · rw [htuA huA, htvC hvA hvC] at htag
        exact False.elim ((arith101_A_C z0 w0 Au huA) htag)
  · by_cases huC : Cu + 2 ≤ w0
    · by_cases hvA : Av + 2 ≤ z0
      · rw [htuB huA huC, htvA hvA] at htag
        exact False.elim ((Ne.symm (arith101_A_B z0 w0 Av Cu hvA huC)) htag)
      · by_cases hvC : Cv + 2 ≤ w0
        · rw [htuB huA huC, htvB hvA hvC] at htag
          rw [hluB huA huC, hlvB hvA hvC] at hlev
          have hCeq : Cu = Cv := arith101_cancel_B htag
          exact wordLe_of_two_coord hbu hbv hu2 hv2 hlev (hBu_le hlev) (le_of_eq hCeq)
        · rw [htuB huA huC, htvC hvA hvC] at htag
          exact False.elim ((arith101_B_C z0 w0 Cu huC) htag)
    · by_cases hvA : Av + 2 ≤ z0
      · rw [htuC huA huC, htvA hvA] at htag
        exact False.elim ((Ne.symm (arith101_A_C z0 w0 Av hvA)) htag)
      · by_cases hvC : Cv + 2 ≤ w0
        · rw [htuC huA huC, htvB hvA hvC] at htag
          exact False.elim ((Ne.symm (arith101_B_C z0 w0 Cv hvC)) htag)
        · rw [htuC huA huC, htvC hvA hvC] at htag
          rw [hluC huA huC, hlvC hvA hvC] at hlev
          have hAuEq := hexceptU huA huC
          have hAvEq := hexceptV hvA hvC
          have hAeq : Au = Av := arith101_succ_eq hAuEq hAvEq
          exact wordLe_of_two_coord hbu hbv hu2 hv2 (le_of_eq hAeq)
            (hBu_le (le_of_eq hAeq)) hlev


theorem tag101_reflect {z0 w0 : Nat} {u v : List Nat}
    (hsz : z0 + w0 ≤ 18)
    (hbu : ∀ x ∈ u, x = 0 ∨ x = 1) (hbv : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hcu : u.count 1 ≤ 2) (hcv : v.count 1 ≤ 2)
    (havu101 : ¬ WordLe [1,0,1] u) (havv101 : ¬ WordLe [1,0,1] v)
    (havuFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) u)
    (havvFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v)
    (htag : tag101 z0 w0 u = tag101 z0 w0 v)
    (hlev : level101 z0 w0 u ≤ level101 z0 w0 v) :
    WordLe u v := by
  classical
  by_cases hu0 : u.count 1 = 0
  · by_cases hv0 : v.count 1 = 0
    · have hu := all_zero_of_count_zero hbu hu0
      have hv := all_zero_of_count_zero hbv hv0
      have hlu : level101 z0 w0 u = u.length := level101_zero_eq hu0
      have hlv : level101 z0 w0 v = v.length := level101_zero_eq hv0
      have hlen : u.length ≤ v.length := by omega
      rw [hu, hv]
      exact wordLe_replicate_zero_of_le hlen
    · have hvpos : 0 < v.count 1 := by omega
      have htu : tag101 z0 w0 u = 36 := tag101_zero_eq hu0
      have htv := tag101_pos_lt36 hsz hbv hcv havv101 havvFirst hvpos
      omega
  · have hupos : 0 < u.count 1 := by omega
    by_cases hv0 : v.count 1 = 0
    · have htv : tag101 z0 w0 v = 36 := tag101_zero_eq hv0
      have htu := tag101_pos_lt36 hsz hbu hcu havu101 havuFirst hupos
      omega
    · by_cases hu1 : u.count 1 = 1
      · by_cases hv1 : v.count 1 = 1
        · exact tag101_reflect_one_one hbu hbv hu1 hv1 htag hlev
        · have hv2 : v.count 1 = 2 := by omega
          have htu := tag101_count_one_lt_s hbu hu1 havuFirst
          have htv := tag101_count_two_ge_s (z0 := z0) (w0 := w0) hv2
          omega
      · have hu2 : u.count 1 = 2 := by omega
        by_cases hv1 : v.count 1 = 1
        · have htv := tag101_count_one_lt_s hbv hv1 havvFirst
          have htu := tag101_count_two_ge_s (z0 := z0) (w0 := w0) hu2
          omega
        · have hv2 : v.count 1 = 2 := by omega
          exact tag101_reflect_two_two hbu hbv hu2 hv2 havu101 havv101
            havuFirst havvFirst htag hlev

end RootedTree
end WeakTree3
