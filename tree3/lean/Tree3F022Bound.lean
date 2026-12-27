import Tree3WordBound

/-! Bounds for the F(0,2,2) tail. -/
set_option maxHeartbeats 4000000
open scoped BigOperators
namespace WeakTree3
namespace RootedTree

theorem tag101_zero_eq {z0 w0 : Nat} {v : List Nat} (h0 : v.count 1 = 0) :
    tag101 z0 w0 v = 36 := by
  simp [tag101, h0]

theorem level101_zero_eq {z0 w0 : Nat} {v : List Nat} (h0 : v.count 1 = 0) :
    level101 z0 w0 v = v.length := by
  simp [level101, h0]

theorem tag101_one_eq {z0 w0 : Nat} {v : List Nat} (h1 : v.count 1 = 1) :
    tag101 z0 w0 v =
      if firstOneIdx v < z0 then firstOneIdx v
      else z0 + (v.length - firstOneIdx v - 1) := by
  simp [tag101, h1]

theorem level101_one_eq {z0 w0 : Nat} {v : List Nat} (h1 : v.count 1 = 1) :
    level101 z0 w0 v =
      if firstOneIdx v < z0 then v.length - firstOneIdx v - 1
      else firstOneIdx v - z0 := by
  simp [level101, h1]

theorem tag101_two_eq {z0 w0 : Nat} {v : List Nat} (h2 : v.count 1 = 2) :
    tag101 z0 w0 v =
      if twoA v + 2 ≤ z0 then z0 + w0 + twoA v
      else if twoC v + 2 ≤ w0 then z0 + w0 + (z0 - 1) + twoC v
      else z0 + w0 + (z0 - 1) + (w0 - 1) := by
  simp [tag101, h2]

theorem level101_two_eq {z0 w0 : Nat} {v : List Nat} (h2 : v.count 1 = 2) :
    level101 z0 w0 v =
      if twoA v + 2 ≤ z0 then twoC v
      else if twoC v + 2 ≤ w0 then twoA v
      else twoC v := by
  simp [level101, h2]


theorem arith101_A_B (z0 w0 Au Cv : Nat) (hA : Au + 2 ≤ z0) (hC : Cv + 2 ≤ w0) :
    z0 + w0 + Au ≠ z0 + w0 + (z0 - 1) + Cv := by omega

theorem arith101_A_C (z0 w0 Au : Nat) (hA : Au + 2 ≤ z0) :
    z0 + w0 + Au ≠ z0 + w0 + (z0 - 1) + (w0 - 1) := by omega

theorem arith101_B_C (z0 w0 Cu : Nat) (hC : Cu + 2 ≤ w0) :
    z0 + w0 + (z0 - 1) + Cu ≠ z0 + w0 + (z0 - 1) + (w0 - 1) := by omega

theorem tag101_reflect_one_one {z0 w0 : Nat} {u v : List Nat}
    (hbu : ∀ x ∈ u, x = 0 ∨ x = 1) (hbv : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hu1 : u.count 1 = 1) (hv1 : v.count 1 = 1)
    (htag : tag101 z0 w0 u = tag101 z0 w0 v)
    (hlev : level101 z0 w0 u ≤ level101 z0 w0 v) :
    WordLe u v := by
  classical
  let zu := firstOneIdx u
  let wu := u.length - zu - 1
  let zv := firstOneIdx v
  let wv := v.length - zv - 1
  have htu : tag101 z0 w0 u = (if zu < z0 then zu else z0 + wu) := by
    rw [tag101_one_eq hu1]
  have hlu : level101 z0 w0 u = (if zu < z0 then wu else zu - z0) := by
    rw [level101_one_eq hu1]
  have htv : tag101 z0 w0 v = (if zv < z0 then zv else z0 + wv) := by
    rw [tag101_one_eq hv1]
  have hlv : level101 z0 w0 v = (if zv < z0 then wv else zv - z0) := by
    rw [level101_one_eq hv1]
  rw [htu, htv] at htag
  rw [hlu, hlv] at hlev
  by_cases hzu : zu < z0 <;> by_cases hzv : zv < z0
  · rw [if_pos hzu, if_pos hzv] at htag hlev
    have hzle : zu ≤ zv := by omega
    have hwle : wu ≤ wv := by omega
    exact wordLe_one_form_of_coords hbu hbv hu1 hv1 hzle hwle
  · rw [if_pos hzu, if_neg hzv] at htag
    omega
  · rw [if_neg hzu, if_pos hzv] at htag
    omega
  · rw [if_neg hzu, if_neg hzv] at htag hlev
    have hzle : zu ≤ zv := by omega
    have hwle : wu ≤ wv := by omega
    exact wordLe_one_form_of_coords hbu hbv hu1 hv1 hzle hwle


end RootedTree
end WeakTree3
