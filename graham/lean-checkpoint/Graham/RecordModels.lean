import Graham.RecordEncoding

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable section
attribute [local instance] Classical.propDecidable
namespace Graham

theorem trims_mem_rawProjections {a : RawBase} {x : Profile}
    (h : GoodProfile (rawId a) x) : trims x a.mask ∈ rawProjections a := by
  classical
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

def jointSet (a b : RawBase) : Finset (Profile × Profile) :=
  Finset.univ.filter fun z => JointProjection a b z.1 z.2

theorem jointSet_card_le (a b : RawBase) : (jointSet a b).card ≤ joint a b :=
  joint_card_le a b

theorem trims_mem_jointSet {a b : RawBase} {x y : Profile}
    (ha : GoodProfile (rawId a) x) (hb : GoodProfile (rawId b) y)
    (hfa : FaceRetained a.mask) (hfb : FaceRetained b.mask)
    (h : SharedFace x y) :
    (trims x a.mask, trims y b.mask) ∈ jointSet a b :=
  by
    simp only [jointSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨trims_mem_rawProjections ha, trims_mem_rawProjections hb,
      sharedFace_trims hfa hfb h⟩

end Graham
