import Graham.MaskTransport
import Graham.LocalBounds

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem mergeKey_absorb {m n : ℕ}
    (h : ∀ d, maskHas m d = true → maskHas n d = true) (k : EdgeKey) :
    mergeKey n (mergeKey m k) = mergeKey n k := by
  cases k with
  | internal d => rfl
  | horizontal d s => rfl
  | diagonal p q u v => rfl
  | slice d s =>
    by_cases hm : maskHas m d = true
    · have hn := h d hm
      simp only [mergeKey, hm, hn, ↓reduceIte]
    · have hm' := Bool.eq_false_iff.mpr hm
      simp only [mergeKey, hm', Bool.false_eq_true, ↓reduceIte]

/-- Reinterpret a witness with a larger agreement mask using a smaller mask. -/
theorem local5_of_mask_subset {g m n : ℕ}
    (h : ∀ d, maskHas m d = true → maskHas n d = true)
    {f : EdgeKey → Bool} (hf : Local5 g n f) :
    Local5 g m (f ∘ mergeKey n) ∧
      ∀ s, horizontalProfile (f ∘ mergeKey n) s = horizontalProfile f s := by
  have he (a b : Vertex 5) : color5 m (f ∘ mergeKey n) a b = color5 n f a b := by
    unfold color5
    change f (mergeKey n (key5 m a b)) = f (key5 n a b)
    rw [← mergeKey_key5 m a b, mergeKey_absorb h, mergeKey_key5]
  constructor
  · refine ⟨hf.1, ?_⟩
    intro a b c d hr hm
    apply hf.2 a b c d hr
    simpa only [Mono, he] using hm
  · intro s
    rfl

/-- Additional slice agreements can only decrease the local capacity. -/
theorem localBound_of_mask_subset {a b : BaseData} {e : Bool} {k : ℕ}
    (hg : a.g = b.g)
    (h : ∀ d, maskHas a.compareMask d = true → maskHas b.compareMask d = true)
    (ha : LocalBound a e k) : LocalBound b e k := by
  intro t xs hx hp
  apply ha t xs
  · simpa only [hg] using hx
  · intro i j hij
    obtain ⟨f,hf,h0,h1⟩ := hp i j hij
    obtain ⟨hf',hh⟩ := local5_of_mask_subset h hf
    exact ⟨_,by simpa only [hg] using hf', (hh false).trans h0, (hh true).trans h1⟩

end Graham
