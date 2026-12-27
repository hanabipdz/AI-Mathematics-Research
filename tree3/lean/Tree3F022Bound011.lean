import Tree3F022Reflect110
import Tree3PatternHelpers

set_option maxHeartbeats 4000000
namespace WeakTree3
namespace RootedTree

noncomputable def tag011 (z0 w0 : Nat) (v : List Nat) : Nat :=
  if v.count 1 = 0 then 36
  else if v.count 1 = 1 then
    let z := firstOneIdx v
    let w := v.length - z - 1
    if z < z0 then z else z0 + w
  else
    let B := twoB v
    let C := twoC v
    let s := z0 + w0
    if B + 2 ≤ z0 then s + B else s + (z0 - 1) + C

noncomputable def level011 (z0 w0 : Nat) (v : List Nat) : Nat :=
  if v.count 1 = 0 then v.length
  else if v.count 1 = 1 then
    let z := firstOneIdx v
    let w := v.length - z - 1
    if z < z0 then w else z - z0
  else
    let B := twoB v
    let C := twoC v
    if B + 2 ≤ z0 then C else B

theorem tag011_zero_eq {z0 w0 : Nat} {v : List Nat} (h0 : v.count 1 = 0) :
    tag011 z0 w0 v = 36 := by simp [tag011, h0]
theorem level011_zero_eq {z0 w0 : Nat} {v : List Nat} (h0 : v.count 1 = 0) :
    level011 z0 w0 v = v.length := by simp [level011, h0]
theorem tag011_one_eq {z0 w0 : Nat} {v : List Nat} (h1 : v.count 1 = 1) :
    tag011 z0 w0 v =
      if firstOneIdx v < z0 then firstOneIdx v
      else z0 + (v.length - firstOneIdx v - 1) := by simp [tag011, h1]
theorem level011_one_eq {z0 w0 : Nat} {v : List Nat} (h1 : v.count 1 = 1) :
    level011 z0 w0 v =
      if firstOneIdx v < z0 then v.length - firstOneIdx v - 1
      else firstOneIdx v - z0 := by simp [level011, h1]
theorem tag011_two_eq {z0 w0 : Nat} {v : List Nat} (h2 : v.count 1 = 2) :
    tag011 z0 w0 v =
      if twoB v + 2 ≤ z0 then z0 + w0 + twoB v
      else z0 + w0 + (z0 - 1) + twoC v := by simp [tag011, h2]
theorem level011_two_eq {z0 w0 : Nat} {v : List Nat} (h2 : v.count 1 = 2) :
    level011 z0 w0 v =
      if twoB v + 2 ≤ z0 then twoC v else twoB v := by simp [level011, h2]

theorem tag011_pos_lt36 {z0 w0 : Nat} {v : List Nat}
    (hsz : z0 + w0 ≤ 18)
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hc2 : v.count 1 ≤ 2)
    (hav011 : ¬ WordLe [0,1,1] v)
    (havFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v)
    (hpos : 0 < v.count 1) : tag011 z0 w0 v < 36 := by
  classical
  unfold tag011
  have h0 : v.count 1 ≠ 0 := by omega
  rw [if_neg h0]
  by_cases h1 : v.count 1 = 1
  · rw [if_pos h1]
    dsimp only
    by_cases hz : firstOneIdx v < z0
    · rw [if_pos hz]; omega
    · rw [if_neg hz]
      have hnotw : ¬ w0 ≤ v.length - firstOneIdx v - 1 := by
        intro hwle
        exact havFirst (wordLe_one_literal_to_one hb h1 (by omega) hwle)
      omega
  · rw [if_neg h1]
    have hc : v.count 1 = 2 := by omega
    have hA0 : twoA v = 0 := twoA_eq_zero_of_avoid011 hb hc hav011
    have hcov := cover011_two hb hc hA0 havFirst
    dsimp only
    by_cases hB : twoB v + 2 ≤ z0
    · rw [if_pos hB]; omega
    · rw [if_neg hB]
      have hCle : twoC v + 1 ≤ w0 := by rcases hcov with h | h; exact False.elim (hB h); exact h
      have hsub : (z0 - 1) + twoC v ≤ z0 + w0 - 1 := by omega
      omega

theorem tag011_lt37 {z0 w0 : Nat} {v : List Nat}
    (hsz : z0 + w0 ≤ 18)
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hc2 : v.count 1 ≤ 2)
    (hav011 : ¬ WordLe [0,1,1] v)
    (havFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v) :
    tag011 z0 w0 v < 37 := by
  classical
  by_cases h0 : v.count 1 = 0
  · rw [tag011_zero_eq h0]; omega
  · have hpos : 0 < v.count 1 := by omega
    have := tag011_pos_lt36 hsz hb hc2 hav011 havFirst hpos
    omega

theorem level011_le_length {z0 w0 : Nat} {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc2 : v.count 1 ≤ 2) :
    level011 z0 w0 v ≤ v.length := by
  classical
  unfold level011
  by_cases h0 : v.count 1 = 0
  · simp [h0]
  · rw [if_neg h0]
    by_cases h1 : v.count 1 = 1
    · rw [if_pos h1]
      dsimp only
      by_cases hz : firstOneIdx v < z0
      · rw [if_pos hz]
        have hform := form_of_firstOneIdx hb h1
        have hlen := congrArg List.length hform
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
        omega
      · rw [if_neg hz]
        have hform := form_of_firstOneIdx hb h1
        have hlen := congrArg List.length hform
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
        omega
    · rw [if_neg h1]
      have hc : v.count 1 = 2 := by omega
      dsimp only
      have hlen := length_of_count_two_form hb hc
      by_cases hB : twoB v + 2 ≤ z0
      · rw [if_pos hB]; omega
      · rw [if_neg hB]; omega

end RootedTree
end WeakTree3
