import GrahamR.PhysicalCover
import Graham.ProjectionCount

namespace Graham
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem commonFace_restrict {x : Profile} {m : ℕ} (hm : FaceRetained m) (u v : Fin 3) :
    commonFace (restrictProfile x m) ((u.val : ℤ)-1) ((v.val : ℤ)-1) =
      commonFace x ((u.val : ℤ)-1) ((v.val : ℤ)-1) := by
  have hi : ∀ i j : Fin 3,
      dirIndex (triple ((i.val : ℤ)-1) ((j.val : ℤ)-1) 0) < 27 := by decide
  unfold commonFace profileBit
  simp only [hi u v, dite_true]
  change (x _ && _) = x _
  have hh : m.testBit (dirIndex (triple ((u.val : ℤ)-1) ((v.val : ℤ)-1) 0)) = true := by
    simpa only [maskHas, hi u v, dite_true] using (hm u v)
  rw [hh, Bool.and_true]

theorem sharedFace_restrict {x y : Profile} {m n : ℕ}
    (hm : FaceRetained m) (hn : FaceRetained n) (h : SharedFace x y) :
    SharedFace (restrictProfile x m) (restrictProfile y n) := by
  intro u v
  rw [commonFace_restrict hm, commonFace_restrict hn]
  exact h u v

/-- Direct joint projection, retaining the common face in each mask. -/
noncomputable def directJointBracketCover (g h m n : ℕ)
    (hm : FaceRetained m) (hn : FaceRetained n) :
    JointBracketCover g h m n SharedFace := by
  classical
  let A := (profiles g).image fun x => restrictProfile x m
  let B := (profiles h).image fun y => restrictProfile y n
  let C := (A ×ˢ B).filter fun z => SharedFace z.1 z.2
  refine ⟨C, ?_⟩
  intro x y hx hy hr
  refine ⟨ProfileBracket.self x hx, ProfileBracket.self y hy, ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, sharedFace_restrict hm hn hr⟩
  · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩

theorem directJointBracketCover_card_le (g h m n : ℕ)
    (hm : FaceRetained m) (hn : FaceRetained n) :
    (directJointBracketCover g h m n hm hn).codes.card ≤
      ∑ w : Fin 512,
        (((profiles g).image fun x => restrictProfile x m).filter
          fun x => faceLabel x false = w.val).card *
        (((profiles h).image fun y => restrictProfile y n).filter
          fun y => faceLabel y true = w.val).card := by
  classical
  let A := (profiles g).image fun x => restrictProfile x m
  let B := (profiles h).image fun y => restrictProfile y n
  have hs : (A ×ˢ B).filter (fun z => SharedFace z.1 z.2) ⊆
      Finset.univ.filter (fun z : Profile × Profile => z.1 ∈ A ∧ z.2 ∈ B ∧ SharedFace z.1 z.2) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_product] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  change ((A ×ˢ B).filter fun z => SharedFace z.1 z.2).card ≤ _
  exact (Finset.card_le_card hs).trans (shared_face_count A B)

end
end Graham
