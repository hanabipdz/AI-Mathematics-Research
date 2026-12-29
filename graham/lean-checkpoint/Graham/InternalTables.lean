import Graham.ProfileExtraction

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Graham

theorem normal_diff_eq_or_reverse : ∀ u v w z : Tail,
    normal (diff u v) = normal (diff w z) →
      diff u v = diff w z ∨ diff u v = diff z w := by
  native_decide

theorem colour_of_normal {C : Tail → Tail → Bool}
    (hs : ∀ u v, C u v = C v u)
    (hd : ∀ u v w z, diff u v = diff w z → C u v = C w z)
    {u v w z : Tail} (h : normal (diff u v) = normal (diff w z)) :
    C u v = C w z := by
  rcases normal_diff_eq_or_reverse u v w z h with he|he
  · exact hd _ _ _ _ he
  · exact (hd _ _ _ _ he).trans (hs z w)

def sampleBase (C : Tail → Tail → Bool) (i : Fin 13) : Bool :=
  let d := baseDirs.getD i.val 0
  C (minusTail d) (plusTail d)

def packBase (f : Fin 13 → Bool) : ℕ :=
  ∑ i : Fin 10, if f ⟨i.val+3, by omega⟩ then 2^i.val else 0

theorem packBase_lt : ∀ f : Fin 13 → Bool, packBase f < 1024 := by
  native_decide

theorem packBase_bits : ∀ f : Fin 13 → Bool,
    f 0 = true → f 1 = false → f 2 = false →
    ∀ i : Fin 13, (1 + 8 * packBase f).testBit i.val = f i := by
  native_decide

theorem baseDirs_index : ∀ i : Fin 13,
    (baseDirs.findIdx fun d => decide (d = baseDirs.getD i.val 0)) = i.val := by
  native_decide

theorem baseDirs_cover : ∀ u v : Tail, u ≠ v → ∃ i : Fin 13,
    baseDirs.getD i.val 0 = normal (diff u v) ∧
    normal (diff (minusTail (baseDirs.getD i.val 0))
      (plusTail (baseDirs.getD i.val 0))) = normal (diff u v) := by
  native_decide

/-- A normalized internal colouring has one of the 1,024 source table codes. -/
theorem internal_table_exists {C : Tail → Tail → Bool}
    (hs : ∀ u v, C u v = C v u)
    (hd : ∀ u v w z, diff u v = diff w z → C u v = C w z)
    (h0 : sampleBase C 0 = true) (h1 : sampleBase C 1 = false)
    (h2 : sampleBase C 2 = false) :
    ∃ g : ℕ, 1024 ≤ g ∧ g < 2048 ∧
      ∀ u v : Tail, u ≠ v → C u v = baseColor g (diff u v) := by
  let f := sampleBase C
  let k := packBase f
  refine ⟨1024 + k, by omega, by have := packBase_lt f; omega, ?_⟩
  intro u v huv
  obtain ⟨i,hi,hd'⟩ := baseDirs_cover u v huv
  have hc : C u v = f i :=
    (colour_of_normal hs hd hd'.symm)
  have hb : baseBit (1024 + k) i.val = f i := by
    simpa only [baseBit, Nat.add_sub_cancel_left, k] using
      packBase_bits f h0 h1 h2 i
  have hj : baseColor (1024 + k) (diff u v) = baseBit (1024+k) i.val := by
    unfold baseColor
    rw [← hi, baseDirs_index]
    simp only [i.isLt, ↓reduceIte]
  exact hc.trans (hb.symm.trans hj.symm)

end Graham
