import Tree3F022Reflect
import Tree3PatternHelpers

set_option maxHeartbeats 4000000
namespace WeakTree3
namespace RootedTree

noncomputable def tag110 (z0 w0 : Nat) (v : List Nat) : Nat :=
  if v.count 1 = 0 then 36
  else if v.count 1 = 1 then
    let z := firstOneIdx v
    let w := v.length - z - 1
    if z < z0 then z else z0 + w
  else
    let A := twoA v
    let B := twoB v
    let s := z0 + w0
    if A + 1 ≤ z0 then s + A else s + z0 + B

noncomputable def level110 (z0 w0 : Nat) (v : List Nat) : Nat :=
  if v.count 1 = 0 then v.length
  else if v.count 1 = 1 then
    let z := firstOneIdx v
    let w := v.length - z - 1
    if z < z0 then w else z - z0
  else
    let A := twoA v
    let B := twoB v
    if A + 1 ≤ z0 then B else A

theorem tag110_zero_eq {z0 w0 : Nat} {v : List Nat} (h0 : v.count 1 = 0) :
    tag110 z0 w0 v = 36 := by simp [tag110, h0]
theorem level110_zero_eq {z0 w0 : Nat} {v : List Nat} (h0 : v.count 1 = 0) :
    level110 z0 w0 v = v.length := by simp [level110, h0]
theorem tag110_one_eq {z0 w0 : Nat} {v : List Nat} (h1 : v.count 1 = 1) :
    tag110 z0 w0 v =
      if firstOneIdx v < z0 then firstOneIdx v
      else z0 + (v.length - firstOneIdx v - 1) := by simp [tag110, h1]
theorem level110_one_eq {z0 w0 : Nat} {v : List Nat} (h1 : v.count 1 = 1) :
    level110 z0 w0 v =
      if firstOneIdx v < z0 then v.length - firstOneIdx v - 1
      else firstOneIdx v - z0 := by simp [level110, h1]
theorem tag110_two_eq {z0 w0 : Nat} {v : List Nat} (h2 : v.count 1 = 2) :
    tag110 z0 w0 v =
      if twoA v + 1 ≤ z0 then z0 + w0 + twoA v
      else z0 + w0 + z0 + twoB v := by simp [tag110, h2]
theorem level110_two_eq {z0 w0 : Nat} {v : List Nat} (h2 : v.count 1 = 2) :
    level110 z0 w0 v =
      if twoA v + 1 ≤ z0 then twoB v else twoA v := by simp [level110, h2]

theorem tag110_pos_lt36 {z0 w0 : Nat} {v : List Nat}
    (hsz : z0 + w0 ≤ 18)
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hc2 : v.count 1 ≤ 2)
    (hav110 : ¬ WordLe [1,1,0] v)
    (havFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v)
    (hpos : 0 < v.count 1) : tag110 z0 w0 v < 36 := by
  classical
  unfold tag110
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
    have hC0 : twoC v = 0 := twoC_eq_zero_of_avoid110 hb hc hav110
    have hcov := cover110_two hb hc hC0 havFirst
    dsimp only
    by_cases hA : twoA v + 1 ≤ z0
    · rw [if_pos hA]
      omega
    · rw [if_neg hA]
      have hBle : twoB v + 2 ≤ w0 := by rcases hcov with h | h; exact False.elim (hA h); exact h
      omega

theorem tag110_lt37 {z0 w0 : Nat} {v : List Nat}
    (hsz : z0 + w0 ≤ 18)
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1)
    (hc2 : v.count 1 ≤ 2)
    (hav110 : ¬ WordLe [1,1,0] v)
    (havFirst : ¬ WordLe (List.replicate z0 0 ++ [1] ++ List.replicate w0 0) v) :
    tag110 z0 w0 v < 37 := by
  classical
  by_cases h0 : v.count 1 = 0
  · rw [tag110_zero_eq h0]; omega
  · have hpos : 0 < v.count 1 := by omega
    have := tag110_pos_lt36 hsz hb hc2 hav110 havFirst hpos
    omega

theorem level110_le_length {z0 w0 : Nat} {v : List Nat}
    (hb : ∀ x ∈ v, x = 0 ∨ x = 1) (hc2 : v.count 1 ≤ 2) :
    level110 z0 w0 v ≤ v.length := by
  classical
  unfold level110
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
      by_cases hA : twoA v + 1 ≤ z0
      · rw [if_pos hA]; omega
      · rw [if_neg hA]; omega

end RootedTree
end WeakTree3
