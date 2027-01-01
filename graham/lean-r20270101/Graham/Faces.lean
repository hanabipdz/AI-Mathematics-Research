import Graham.Profiles

noncomputable section
open scoped BigOperators
namespace Graham

def SharedFace (x y : Profile) : Prop :=
  ∀ u v : Fin 3, commonFace x ((u.val : ℤ)-1) ((v.val : ℤ)-1) =
    !(commonFace y ((v.val : ℤ)-1) ((u.val : ℤ)-1))

theorem sharedFace_zero {x y : Profile} (h : SharedFace x y) :
    x 26 = !(y 26) := by
  have hz : commonFace x 0 0 = !(commonFace y 0 0) := by
    simpa using h 1 1
  have hi : dirIndex (triple 0 0 0) = 26 := by decide
  simpa [commonFace, profileBit, hi] using hz

def FaceRetained (mask : ℕ) : Prop :=
  ∀ u v : Fin 3, maskHas mask (triple ((u.val : ℤ)-1) ((v.val : ℤ)-1) 0) = true

theorem faceLabel_of_project {x y : Profile} {mask : ℕ} (hm : FaceRetained mask)
    (h : project x mask = project y mask) :
    faceLabel x false = faceLabel y false ∧ faceLabel x true = faceLabel y true := by
  have hi : ∀ u v : Fin 3,
      dirIndex (triple ((u.val : ℤ)-1) ((v.val : ℤ)-1) 0) < 27 := by decide
  have hf : ∀ u v : Fin 3,
      commonFace x ((u.val : ℤ)-1) ((v.val : ℤ)-1) =
        commonFace y ((u.val : ℤ)-1) ((v.val : ℤ)-1) := by
    intro u v
    unfold commonFace profileBit
    simp only [hi u v, dite_true]
    exact project_at h _ (hm u v)
  constructor <;> unfold faceLabel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rw [hf u v]
  · simp only [↓reduceIte]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rw [hf v u]

theorem sharedFace_label {x y : Profile} (h : SharedFace x y) :
    faceLabel x false = faceLabel y true := by
  unfold faceLabel
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [h u v]

theorem faceLabel_lt (x : Profile) (sw : Bool) : faceLabel x sw < 512 := by
  have h : faceLabel x sw ≤ ∑ i : Fin 3, ∑ j : Fin 3, 2^(i.val + 3*j.val) := by
    unfold faceLabel
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    dsimp only
    split_ifs <;> simp
  have he : (∑ i : Fin 3, ∑ j : Fin 3, 2^(i.val + 3*j.val) : ℕ) = 511 := by decide
  omega

end Graham
