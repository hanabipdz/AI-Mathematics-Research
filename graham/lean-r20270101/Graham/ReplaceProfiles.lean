import Graham.FullSliceReplacement
import Graham.MaskTransport

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Replace only full-support slice directions present in the profile. -/
def replaceFull (f : EdgeKey → Bool) (z : Bool → Profile) : EdgeKey → Bool
  | .slice d s =>
    if (∀ i : Fin 3, d i ≠ 0) ∧ dirIndex d < 27
    then profileBit (z s) d else f (.slice d s)
  | k => f k

theorem dirIndex_decode {d : Direction} (h : dirIndex d < 27) :
    tailDirs.getD (dirIndex d) 0 = d := by
  have hl : dirIndex d < tailDirs.length := by
    have : tailDirs.length = 27 := by decide
    omega
  unfold dirIndex at hl ⊢
  rw [List.getD_eq_getElem _ _ hl]
  exact of_decide_eq_true (List.findIdx_getElem (p := fun e => decide (e = d)) (w := hl))

theorem dirIndex_le (d : Direction) : dirIndex d ≤ 27 := by
  have hl : tailDirs.length = 27 := by decide
  unfold dirIndex
  exact hl ▸ List.findIdx_le_length

theorem mask_index_valid {m : ℕ} (hm : m < 2^27) (d : Direction)
    (hd : maskHas m d = true) : dirIndex d < 27 := by
  have hl := dirIndex_le d
  by_contra hn
  have he : dirIndex d = 27 := by omega
  have hh : m.testBit 27 = false := Nat.testBit_lt_two_pow hm
  simp [maskHas, he, hh] at hd

theorem tail_index_inverse : ∀ i : Fin 27, dirIndex (tailDirs.getD i.val 0) = i.val := by
  native_decide

theorem replaceFull_same (f : EdgeKey → Bool) (z : Bool → Profile) (k : EdgeKey)
    (h : ¬ FullSliceKey k) : replaceFull f z k = f k := by
  cases k with
  | slice d s =>
    have hn : ¬ ∀ i : Fin 3, d i ≠ 0 := h
    simp [replaceFull, hn]
  | internal _ => rfl
  | horizontal _ _ => rfl
  | diagonal _ _ _ _ => rfl

theorem replaceFull_profile (f : EdgeKey → Bool) (z : Bool → Profile)
    (h : ∀ s (i : Fin 27), (¬ ∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0) →
      z s i = f (.slice (tailDirs.getD i.val 0) s)) (s : Bool) :
    sliceFromKeys (replaceFull f z) s = z s := by
  funext i
  have hi := tail_index_inverse i
  have hil : dirIndex (tailDirs.getD i.val 0) < 27 := by rw [hi]; exact i.isLt
  by_cases hf : ∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0
  · have hp : (∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0) ∧
        dirIndex (tailDirs.getD i.val 0) < 27 := ⟨hf, hil⟩
    change (if _ then _ else _) = _
    rw [if_pos hp]
    simp only [profileBit, hi, i.isLt, dite_true]
  · change (if _ then _ else _) = _
    have hp : ¬ ((∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0) ∧
        dirIndex (tailDirs.getD i.val 0) < 27) := fun hh => hf hh.1
    rw [if_neg hp]
    exact (h s i hf).symm

theorem replaceFull_keep {f : EdgeKey → Bool} {z : Bool → Profile} {e : Bool}
    (h : ∀ s (i : Fin 27), (∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0) →
      z s i = e → f (.slice (tailDirs.getD i.val 0) s) = e) :
    ∀ k, FullSliceKey k → replaceFull f z k = e → f k = e := by
  intro k hk he
  cases k with
  | slice d s =>
    change (∀ i : Fin 3, d i ≠ 0) at hk
    by_cases hi : dirIndex d < 27
    · let i : Fin 27 := ⟨dirIndex d, hi⟩
      have hd : tailDirs.getD i.val 0 = d := dirIndex_decode hi
      have hp : profileBit (z s) d = e := by
        change (if _ then _ else _) = _ at he
        rw [if_pos ⟨hk,hi⟩] at he
        exact he
      have hp' : z s i = e := by simpa only [profileBit, hi, dite_true] using hp
      simpa only [hd] using h s i (by simpa only [hd] using hk) hp'
    · change (if _ then _ else _) = _ at he
      rw [if_neg (fun hh => hi hh.2)] at he
      exact he
  | internal _ => exact False.elim hk
  | horizontal _ _ => exact False.elim hk
  | diagonal _ _ _ _ => exact False.elim hk

/-- The replacement lemma stated directly for the two target profiles. -/
theorem local5_replace_profiles {g : ℕ} {f : EdgeKey → Bool}
    {z : Bool → Profile} {e : Bool} (hf : Local5 g 0 f)
    (hflat : ∀ s, f (.horizontal (fun _ => 0) s) = e)
    (hn : ∀ s (i : Fin 27), (¬ ∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0) →
      z s i = f (.slice (tailDirs.getD i.val 0) s))
    (hk : ∀ s (i : Fin 27), (∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0) →
      z s i = e → f (.slice (tailDirs.getD i.val 0) s) = e)
    (hg : ∀ s, GoodProfile g (z s)) :
    ∃ f' : EdgeKey → Bool, Local5 g 0 f' ∧
      (∀ s, sliceFromKeys f' s = z s) ∧
      (∀ s, horizontalProfile f' s = horizontalProfile f s) ∧
      (∀ k, (∀ d s, k = .slice d s → ¬ (∀ i : Fin 3, d i ≠ 0)) → f' k = f k) := by
  let f' := replaceFull f z
  have hp : ∀ s, sliceFromKeys f' s = z s := replaceFull_profile f z hn
  refine ⟨f', ?_, hp, ?_, ?_⟩
  · apply local5_replace_full_profiles hf (replaceFull_same f z)
      (replaceFull_keep hk) hflat
    intro s
    rw [hp]
    exact hg s
  · intro s
    rfl
  · intro k h
    cases k with
    | slice d s => exact replaceFull_same f z _ (h d s rfl)
    | internal _ => rfl
    | horizontal _ _ => rfl
    | diagonal _ _ _ _ => rfl

end Graham
