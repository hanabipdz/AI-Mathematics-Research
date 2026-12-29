import Graham.SliceSystems

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable section
attribute [local instance] Classical.propDecidable
namespace Graham

/-- The joint-mode bound from two physical slice systems. Face agreement is
    needed both for horizontal profiles and for the recorded slice profiles. -/
theorem paired_positions_bound {a b : RawBase} {t : ℕ} {X : Type*} [Fintype X]
    (s : SliceSystem a t X) (z : SliceSystem b t X)
    (ha : a ∈ rawBases) (hb : b ∈ rawBases)
    (hf : ∀ x y, x ≠ y → ∀ i, SharedFace (s.horizontal x y i) (z.horizontal x y i))
    (hf' : ∀ x ij, SharedFace (s.slice x ij) (z.slice x ij))
    {m n : ℕ} (hm : LocalBound (rawModel a) true m)
    (hn : LocalBound (rawModel b) true n) (ht : m+n < t) :
    Fintype.card X ≤ (joint a b)^(t.choose 2) := by
  have hi := paired_record_injective s z hf hm hn ht
  apply joint_records_bound a b t s.slice z.slice s.slice_good z.slice_good
    (raw_masks_retain_face a ha) (raw_masks_retain_face b hb) hf'
  intro x y hxy hx hy
  apply hxy
  apply hi
  apply Prod.ext
  · funext ij
    exact hx ij
  · funext ij
    exact hy ij

end Graham
