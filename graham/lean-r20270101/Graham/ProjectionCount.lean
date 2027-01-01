import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Graham.Faces
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Graham

theorem shared_face_count (A B : Finset Profile) :
    (Finset.univ.filter fun z : Profile × Profile =>
      z.1 ∈ A ∧ z.2 ∈ B ∧ SharedFace z.1 z.2).card ≤
      ∑ w : Fin 512, (A.filter fun x => faceLabel x false = w.val).card *
        (B.filter fun y => faceLabel y true = w.val).card := by
  classical
  let T (w : Fin 512) :=
    (A.filter fun x => faceLabel x false = w.val) ×ˢ
      (B.filter fun y => faceLabel y true = w.val)
  have hs : (Finset.univ.filter fun z : Profile × Profile =>
      z.1 ∈ A ∧ z.2 ∈ B ∧ SharedFace z.1 z.2) ⊆ Finset.univ.biUnion T := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have ha := hz.1
    have hb := hz.2.1
    have hh := hz.2.2
    let w : Fin 512 := ⟨faceLabel z.1 false, faceLabel_lt _ _⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨w, Finset.mem_univ _, ?_⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨ha, rfl⟩,
       Finset.mem_filter.mpr ⟨hb, (sharedFace_label hh).symm⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hs
    _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin 512)), (T w).card := Finset.card_biUnion_le
    _ = _ := by simp [T]

end Graham
