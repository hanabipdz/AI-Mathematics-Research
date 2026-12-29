import Graham.CountingBase
import Graham.EfficientEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable section
attribute [local instance] Classical.propDecidable
namespace Graham

/-- A canonical integer encoding of all 27 profile bits. -/
def fullMask : ℕ := 2^27 - 1

theorem fullMask_bits (i : Fin 27) : fullMask.testBit i.val = true := by
  have h : ∀ j : Fin 27, fullMask.testBit j.val = true := by native_decide
  exact h i

theorem enumProfile_project_full (x : Profile) :
    enumProfile (project x fullMask) = x := by
  funext i
  simp only [enumProfile, project_testBit, fullMask_bits, Bool.and_true]

theorem project_full_injective : Function.Injective (fun x : Profile => project x fullMask) := by
  intro x y h
  exact (enumProfile_project_full x).symm.trans
    ((congrArg enumProfile h).trans (enumProfile_project_full y))

/-- Compute projected profiles as integers using the certified enumeration. -/
def projectionCode (a : RawBase) (n : ℕ) : ℕ :=
  project (trims (enumProfile n) a.mask) fullMask

def projectionCodes (a : RawBase) : Finset ℕ :=
  ((efficientProfiles (rawId a)).map (projectionCode a)).toFinset

theorem projectionCodes_eq (a : RawBase) :
    (rawProjections a).image (fun x => project x fullMask) = projectionCodes a := by
  ext n
  constructor
  · intro hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
    have hy' : GoodProfile (rawId a) y := (Finset.mem_filter.mp hy).2
    obtain ⟨k,hk,hky⟩ := good_in_efficientProfiles hy'
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨k,hk,?_⟩
    simp only [projectionCode, hky, he]
  · intro hn
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    apply Finset.mem_image.mpr
    refine ⟨trims (enumProfile k) a.mask, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨enumProfile k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_efficientProfiles hk⟩, rfl⟩

theorem projectionSize_eq_codes (a : RawBase) :
    projectionSize a = (projectionCodes a).card := by
  unfold projectionSize
  rw [← projectionCodes_eq, Finset.card_image_of_injective _ project_full_injective]

theorem faceCount_eq_codes (a : RawBase) (swapped : Bool) (w : Fin 512) :
    faceCount a swapped w =
      ((projectionCodes a).filter fun n => faceLabel (enumProfile n) swapped = w.val).card := by
  unfold faceCount
  have he : (((rawProjections a).filter fun x => faceLabel x swapped = w.val).image
      (fun x => project x fullMask)) =
      ((projectionCodes a).filter fun n => faceLabel (enumProfile n) swapped = w.val) := by
    ext n
    constructor
    · intro hn
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hx,hf⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨projectionCodes_eq a ▸ Finset.mem_image.mpr ⟨x,hx,rfl⟩,
          by simpa only [enumProfile_project_full] using hf⟩
    · intro hn
      obtain ⟨hn,hf⟩ := Finset.mem_filter.mp hn
      rw [← projectionCodes_eq] at hn
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨hx,by simpa only [enumProfile_project_full] using hf⟩,rfl⟩
  rw [← he, Finset.card_image_of_injective _ project_full_injective]

end Graham
