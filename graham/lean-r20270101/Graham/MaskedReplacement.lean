import Graham.ReplaceProfiles

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Read a masked certificate on the unmerged keys. -/
theorem local5_unmerge {g m : ℕ} {f : EdgeKey → Bool} (hf : Local5 g m f) :
    Local5 g 0 (f ∘ mergeKey m) := by
  refine ⟨hf.1, ?_⟩
  intro a b c d hr hm
  apply hf.2 a b c d hr
  have he (x y : Vertex 5) : color5 0 (f ∘ mergeKey m) x y = color5 m f x y := by
    exact congrArg f (mergeKey_key5 m x y)
  simpa only [Mono, he] using hm

theorem unmerge_sameSlice (f : EdgeKey → Bool) (m : ℕ) :
    SameSliceProjection m (f ∘ mergeKey m) := by
  intro d hd
  simp [Function.comp_def, mergeKey, hd]

/-- Agreement of replacement profiles on retained directions ensures that
    the result still respects the mask. -/
theorem replaceFull_sameSlice {f : EdgeKey → Bool} {z : Bool → Profile} {m : ℕ}
    (hz : ∀ i : Fin 27, maskHas m (tailDirs.getD i.val 0) = true →
      z false i = z true i) :
    SameSliceProjection m (replaceFull (f ∘ mergeKey m) z) := by
  intro d hd
  by_cases hfull : (∀ i : Fin 3, d i ≠ 0) ∧ dirIndex d < 27
  · let i : Fin 27 := ⟨dirIndex d, hfull.2⟩
    have hi : tailDirs.getD i.val 0 = d := dirIndex_decode hfull.2
    have hh := hz i (by simpa only [hi] using hd)
    simp only [replaceFull]
    rw [if_pos hfull, if_pos hfull]
    simpa only [profileBit, hfull.2, dite_true] using hh
  · simp only [replaceFull, if_neg hfull, Function.comp_apply, mergeKey, hd,
      ↓reduceIte]

/-- Replace the two vertical profiles of a local witness while retaining
    its horizontal profiles and the original mask. -/
theorem local5_masked_replace {g m : ℕ} {f : EdgeKey → Bool}
    {z : Bool → Profile} {e : Bool} (hf : Local5 g m f)
    (hflat : ∀ s, horizontalProfile f s 26 = e)
    (hn : ∀ s (i : Fin 27), (¬ ∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0) →
      z s i = (f ∘ mergeKey m) (.slice (tailDirs.getD i.val 0) s))
    (hk : ∀ s (i : Fin 27), (∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0) →
      z s i = e → (f ∘ mergeKey m) (.slice (tailDirs.getD i.val 0) s) = e)
    (hg : ∀ s, GoodProfile g (z s))
    (hm : ∀ i : Fin 27, maskHas m (tailDirs.getD i.val 0) = true →
      z false i = z true i) :
    ∃ f' : EdgeKey → Bool, Local5 g m f' ∧
      (∀ s, horizontalProfile f' s = horizontalProfile f s) ∧
      (∀ s, sliceFromKeys f' s = z s) := by
  have hzero : tailDirs.getD 26 0 = (fun _ => 0 : Direction) := by native_decide
  let f0 := f ∘ mergeKey m
  have hflat0 : ∀ s, f0 (.horizontal (fun _ => 0) s) = e := by
    intro s
    have hh := hflat s
    change f (.horizontal (tailDirs.getD 26 0) s) = e at hh
    rw [hzero] at hh
    exact hh
  have hr : Local5 g 0 (replaceFull f0 z) := by
    apply local5_replace_full_profiles (local5_unmerge hf) (replaceFull_same f0 z)
      (replaceFull_keep hk) hflat0
    intro s
    rw [replaceFull_profile f0 z hn]
    exact hg s
  refine ⟨replaceFull f0 z, local5_merge (replaceFull_sameSlice hm) hr, ?_, ?_⟩
  · intro s
    rfl
  · intro s
    exact replaceFull_profile f0 z hn s

end Graham
