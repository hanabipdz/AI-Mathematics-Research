import Tree3Colored

/-! Direct controlled bounds for two-dimensional products and finite codes. -/
set_option maxHeartbeats 4000000
namespace WeakTree3

/-- A coordinatewise-bad sequence of pairs whose coordinate sum is
controlled by `T + index` has very small length.  We use the first pair
as a pivot and colour the rest by one of its two coordinates. -/
theorem product2_bound {n T : Nat} (A B : Fin n → Nat)
    (hcost : ∀ i, A i + B i ≤ T + i.val)
    (hbad : ∀ i j, i < j → ¬ (A i ≤ A j ∧ B i ≤ B j)) :
    n ≤ (2*T+2) * 2^T := by
  classical
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst n
    exact Nat.zero_le _
  let i0 : Fin n := ⟨0, hn⟩
  let a0 := A i0
  let b0 := B i0
  have hsum0 : a0 + b0 ≤ T := by
    have := hcost i0
    simpa [i0] using this
  let f : Fin (n-1) → Fin n := fun k =>
    ⟨k.val+1, by have := k.isLt; omega⟩
  have hfval : ∀ k, (f k).val = k.val+1 := fun k => rfl
  let tag : Fin (n-1) → Nat := fun k =>
    if A (f k) < a0 then A (f k) else a0 + B (f k)
  let level : Fin (n-1) → Nat := fun k =>
    if A (f k) < a0 then B (f k) else A (f k)
  have htag_lt : ∀ k, tag k < T := by
    intro k
    have hbad0 : ¬ (a0 ≤ A (f k) ∧ b0 ≤ B (f k)) := by
      have hlt : i0 < f k := by
        change (0:Nat) < (f k).val
        rw [hfval k]
        omega
      have := hbad i0 (f k) hlt
      simpa [a0, b0] using this
    by_cases hlt : A (f k) < a0
    · have h1 : tag k = A (f k) := by dsimp only [tag]; rw [if_pos hlt]
      rw [h1]
      omega
    · have hbi : B (f k) < b0 := by
        by_contra hge
        exact hbad0 ⟨by omega, by omega⟩
      have h2 : tag k = a0 + B (f k) := by dsimp only [tag]; rw [if_neg hlt]
      rw [h2]
      omega
  have hsum : ∀ k, tag k + level k ≤ (2*T+1) + k.val := by
    intro k
    have hc := hcost (f k)
    have hf := hfval k
    by_cases hlt : A (f k) < a0
    · have ht : tag k = A (f k) := by dsimp only [tag]; rw [if_pos hlt]
      have hl : level k = B (f k) := by dsimp only [level]; rw [if_pos hlt]
      rw [ht, hl]
      omega
    · have ht : tag k = a0 + B (f k) := by dsimp only [tag]; rw [if_neg hlt]
      have hl : level k = A (f k) := by dsimp only [level]; rw [if_neg hlt]
      rw [ht, hl]
      omega
  have hdesc : ∀ k l : Fin (n-1), k < l → tag k = tag l → level l < level k := by
    intro k l hkl hteq
    have hij : f k < f l := by
      change (f k).val < (f l).val
      rw [hfval k, hfval l]
      have : k.val < l.val := hkl
      omega
    have hnot : ¬ (A (f k) ≤ A (f l) ∧ B (f k) ≤ B (f l)) := hbad (f k) (f l) hij
    by_cases hki : A (f k) < a0 <;> by_cases hlj : A (f l) < a0
    · have htk : tag k = A (f k) := by dsimp only [tag]; rw [if_pos hki]
      have htl : tag l = A (f l) := by dsimp only [tag]; rw [if_pos hlj]
      have hlk : level k = B (f k) := by dsimp only [level]; rw [if_pos hki]
      have hll : level l = B (f l) := by dsimp only [level]; rw [if_pos hlj]
      rw [htk, htl] at hteq
      rw [hlk, hll]
      apply not_le.mp
      intro hle
      exact hnot ⟨le_of_eq hteq, hle⟩
    · have htk : tag k = A (f k) := by dsimp only [tag]; rw [if_pos hki]
      have htl : tag l = a0 + B (f l) := by dsimp only [tag]; rw [if_neg hlj]
      rw [htk, htl] at hteq
      omega
    · have htk : tag k = a0 + B (f k) := by dsimp only [tag]; rw [if_neg hki]
      have htl : tag l = A (f l) := by dsimp only [tag]; rw [if_pos hlj]
      rw [htk, htl] at hteq
      omega
    · have htk : tag k = a0 + B (f k) := by dsimp only [tag]; rw [if_neg hki]
      have htl : tag l = a0 + B (f l) := by dsimp only [tag]; rw [if_neg hlj]
      have hlk : level k = A (f k) := by dsimp only [level]; rw [if_neg hki]
      have hll : level l = A (f l) := by dsimp only [level]; rw [if_neg hlj]
      rw [htk, htl] at hteq
      have hBeq : B (f k) = B (f l) := by omega
      rw [hlk, hll]
      apply not_le.mp
      intro hle
      exact hnot ⟨hle, le_of_eq hBeq⟩
  have hbound := colored_desc_bound (n := n-1) (t := 2*T+1) (K := T)
    tag level htag_lt hsum hdesc
  have hfinal : (2*T+1) + (n-1) ≤ (2*T+2) * 2^T := by
    have hrewrite : (2*T+1) + (n-1) = (2*T+1) + (n - 1) := rfl
    simpa using hbound
  omega

/-- An injective code into `Fin K` bounds a sequence length by `K`. -/
theorem length_le_of_code_injective {n K : Nat} (code : Fin n → Fin K)
    (hinj : Function.Injective code) : n ≤ K := by
  have h := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_fin] using h

/-- For a bad sequence, a code is injective when equal codes only occur
for earlier-to-later embeddings. -/
theorem code_injective_of_bad {n : Nat} {α : Type} (seq : Fin n → RootedTree)
    (hb : ∀ i j, i < j → ¬ Embeds (seq i) (seq j))
    (code : Fin n → α)
    (hcode : ∀ i j, i < j → code i = code j → Embeds (seq i) (seq j)) :
    Function.Injective code := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hb i j hlt (hcode i j hlt hij)
  · exact hb j i hgt (hcode j i hgt hij.symm)

end WeakTree3
