import Graham.Profiles

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The only keys changed by a mask are the two slice keys. -/
def mergeKey (m : ℕ) : EdgeKey → EdgeKey
  | .slice d s => .slice d (if maskHas m d then false else s)
  | k => k

theorem mergeKey_oriented (m p q : ℕ) (a b : Tail) :
    mergeKey m (orientedKey 0 p q a b) = orientedKey m p q a b := by
  unfold orientedKey
  by_cases hp : p = q
  · simp [hp, mergeKey]
  · by_cases hh : p / 2 = q / 2
    · simp [hp, hh, mergeKey]
    · by_cases hs : p % 2 = q % 2
      · simp [hp, hh, hs, mergeKey, maskHas]
      · simp [hp, hh, hs, mergeKey]

theorem mergeKey_key5 (m : ℕ) (a b : Vertex 5) :
    mergeKey m (key5 0 a b) = key5 m a b := by
  unfold key5
  dsimp only
  split <;> exact mergeKey_oriented _ _ _ _ _

theorem mergeKey_eval {m : ℕ} {f : EdgeKey → Bool}
    (h : SameSliceProjection m f) (k : EdgeKey) :
    f (mergeKey m k) = f k := by
  cases k with
  | internal d => rfl
  | horizontal d s => rfl
  | diagonal p q u v => rfl
  | slice d s =>
    by_cases hd : maskHas m d = true
    · cases s
      · simp [mergeKey, hd]
      · simpa [mergeKey, hd] using h d hd
    · have hd' : maskHas m d = false := Bool.eq_false_iff.mpr hd
      simp [mergeKey, hd']

theorem color5_mask_eq {m : ℕ} {f : EdgeKey → Bool}
    (h : SameSliceProjection m f) (a b : Vertex 5) :
    color5 m f a b = color5 0 f a b := by
  unfold color5
  rw [← mergeKey_key5]
  exact mergeKey_eval h _

/-- A certificate at mask zero extends to any mask whose merged slices agree. -/
theorem local5_merge {g m : ℕ} {f : EdgeKey → Bool}
    (h : SameSliceProjection m f) (hf : Local5 g 0 f) : Local5 g m f := by
  refine ⟨hf.1, ?_⟩
  intro a b c d hr hm
  apply hf.2 a b c d hr
  simpa only [Mono, color5_mask_eq h] using hm

theorem local5_merge_iff {g m : ℕ} {f : EdgeKey → Bool}
    (h : SameSliceProjection m f) : Local5 g m f ↔ Local5 g 0 f := by
  constructor
  · intro hf
    refine ⟨hf.1, ?_⟩
    intro a b c d hr hm
    apply hf.2 a b c d hr
    simpa only [Mono, color5_mask_eq h] using hm
  · exact local5_merge h

end Graham
