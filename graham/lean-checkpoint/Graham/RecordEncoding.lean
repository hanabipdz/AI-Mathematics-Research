import Graham.LocalCounting

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable section
attribute [local instance] Classical.propDecidable
namespace Graham

/-- Code a finite alphabet in a possibly larger one. -/
def finiteCode (α : Type*) [Fintype α] (n : ℕ) (h : Fintype.card α ≤ n) :
    α → Fin n := fun x => Fin.castLE h (Fintype.equivFin α x)

theorem finiteCode_injective (α : Type*) [Fintype α] (n : ℕ)
    (h : Fintype.card α ≤ n) : Function.Injective (finiteCode α n h) :=
  (Fin.castLE_injective _).comp (Fintype.equivFin α).injective

theorem commonFace_trims (x : Profile) {m : ℕ} (hm : FaceRetained m) (u v : Fin 3) :
    commonFace (trims x m) ((u.val : ℤ)-1) ((v.val : ℤ)-1) =
      commonFace x ((u.val : ℤ)-1) ((v.val : ℤ)-1) := by
  have hi : ∀ i j : Fin 3,
      dirIndex (triple ((i.val : ℤ)-1) ((j.val : ℤ)-1) 0) < 27 := by native_decide
  simp only [commonFace, profileBit, hi u v, dite_true, trims]
  have hh := hm u v
  unfold maskHas at hh
  simp [hh]

theorem sharedFace_trims {x y : Profile} {m n : ℕ}
    (hx : FaceRetained m) (hy : FaceRetained n) (h : SharedFace x y) :
    SharedFace (trims x m) (trims y n) := by
  intro u v
  simpa only [commonFace_trims _ hx, commonFace_trims _ hy] using h u v

end Graham
