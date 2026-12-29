import Graham.RecordModels
import Graham.Coordinates

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Graham

/-- A compatible pair of full profiles certifies a positive joint count.
    Retaining the shared face is essential for the projected labels. -/
theorem joint_pos_of_profiles {a b : RawBase} {x y : Profile}
    (hx : GoodProfile (rawId a) x) (hy : GoodProfile (rawId b) y)
    (ha : FaceRetained a.mask) (hb : FaceRetained b.mask)
    (hxy : SharedFace x y) : 0 < joint a b := by
  classical
  have hxt := trims_mem_rawProjections hx
  have hyt := trims_mem_rawProjections hy
  have hst := sharedFace_trims ha hb hxy
  have he := sharedFace_label hst
  let w : Fin 512 := ⟨faceLabel (trims x a.mask) false, faceLabel_lt _ _⟩
  have h0 : 0 < faceCount a false w := by
    unfold faceCount
    apply Finset.card_pos.mpr
    exact ⟨trims x a.mask, Finset.mem_filter.mpr ⟨hxt, rfl⟩⟩
  have h1 : 0 < faceCount b true w := by
    unfold faceCount
    apply Finset.card_pos.mpr
    exact ⟨trims y b.mask, Finset.mem_filter.mpr ⟨hyt, he.symm⟩⟩
  unfold joint
  exact lt_of_lt_of_le (Nat.mul_pos h0 h1)
    (Finset.single_le_sum (fun i _ => Nat.zero_le
      (faceCount a false i * faceCount b true i)) (Finset.mem_univ w))

end Graham
