import GrahamR.CycleBase
import GrahamR.EventAssembly

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Realize a pair of consecutive slots with their common physical edges. -/
def jointEvent_of_slot {H M l b l₀ l₁ l₂ d : ℕ}
    {u₀ : Fin 4 → Vertex l₀} {u₁ : Fin 4 → Vertex l₁} {u₂ : Fin 4 → Vertex l₂}
    (hᵢ₀ : Function.Injective u₀) (hᵢ₁ : Function.Injective u₁) (hᵢ₂ : Function.Injective u₂)
    (h₀ : Rect (u₀ 0) (u₀ 1) (u₀ 2) (u₀ 3))
    (h₁ : Rect (u₁ 0) (u₁ 1) (u₁ 2) (u₁ 3))
    (h₂ : Rect (u₂ 0) (u₂ 1) (u₂ 2) (u₂ 3))
    (χ : Vertex ((((l+b)+l₀)+l₁)+l₂) → Vertex ((((l+b)+l₀)+l₁)+l₂) → Bool)
    (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (ha : ∀ x y, LabelAlignment (crossLabelColour u₀ u₁ u₂ χ x y))
    (r : Fin H → Vertex l) (v : Fin M → Vertex b)
    (hr : Function.Injective r) (hv : Function.Injective v)
    (s : JointSlot) (a c : CycleNode)
    (act : Fin H → Fin M → Bool)
    (hm : ∀ h i, act h i = true →
      MatchesSlot (physicalSlotCode hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂ hs hn (joinWords (r h) (v i)))
        s.1 s.2.1 (rawCode (nodeBase (cycleSwap a))))
    (hm' : ∀ h i, act h i = true →
      MatchesSlot (physicalSlotCode hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂ hs hn (joinWords (r h) (v i)))
        (s.1+1) (jointNext s) (rawCode (nodeBase c)))
    (A B : BaseData) (hA : A.g = nodeBase a) (hB : B.g = nodeBase c)
    (C : JointBracketCover A.g B.g A.compareMask B.compareMask SharedFace)
    (hc : C.codes.card ≤ d) (hd : 0 < d) :
    JointEvent H M l b ((((l+b)+l₀)+l₁)+l₂) l b ((((l+b)+l₀)+l₁)+l₂) d := by
  let E := physicalWalkEmbedding (p := l+b) u₀ u₁ u₂ hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂
    (jointEdges s) (jointEdges_distinct s) s.1
  let E' := physicalWalkEmbedding (p := l+b) u₀ u₁ u₂ hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂
    (jointEdges s) (jointEdges_distinct s) (s.1+1)
  have he : E.Stable χ := physicalWalkEmbedding_stable u₀ u₁ u₂ hᵢ₀ hᵢ₁ hᵢ₂
    h₀ h₁ h₂ χ ha (jointEdges s) (jointEdges_distinct s) s.1
  have he' : E'.Stable χ := physicalWalkEmbedding_stable u₀ u₁ u₂ hᵢ₀ hᵢ₁ hᵢ₂
    h₀ h₁ h₂ χ ha (jointEdges s) (jointEdges_distinct s) (s.1+1)
  refine ⟨swapEmbedding E, E', r, r, hr, hr, v, v, hv, hv,
    walkRecolor χ s.1, walkRecolor χ (s.1+1),
    walkRecolor_sym hs _, walkRecolor_sym hs _, walkRecolor_noRect hn _,
    walkRecolor_noRect hn _, swapEmbedding_stable E _ (physicalWalkEmbedding_recolor_stable E χ he _),
    physicalWalkEmbedding_recolor_stable E' χ he' _, A, B, act, ?_, ?_, ?_, ?_, C, hc, hd⟩
  · intro h i hi x y hxy
    have hh := physical_slot_internal hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂ hs hn ha
      (joinWords (r h) (v i)) s.1 s.2.1 (nodeBase (cycleSwap a))
      (nodeBase_ge _) (by simpa only [nodeBase_code] using hm h i hi)
    change recolor _ (χ (labelPoint u₀ u₁ u₂ _ (walkPicked (jointEdges s) s.1 (swapLast x)))
      (labelPoint u₀ u₁ u₂ _ (walkPicked (jointEdges s) s.1 (swapLast y)))) = _
    rw [jointEdges_departing, jointEdges_departing, hA, ← nodeBase_swap_table a x y]
    exact hh _ _ (by
      intro h
      apply hxy
      funext z
      fin_cases z
      · exact congrFun h 0
      · exact congrFun h 2
      · exact congrFun h 1)
  · intro h i hi x y hxy
    have hh := physical_slot_internal hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂ hs hn ha
      (joinWords (r h) (v i)) (s.1+1) (jointNext s) (nodeBase c)
      (nodeBase_ge _) (by simpa only [nodeBase_code] using hm' h i hi)
    change recolor _ (χ (labelPoint u₀ u₁ u₂ _ (walkPicked (jointEdges s) (s.1+1) x))
      (labelPoint u₀ u₁ u₂ _ (walkPicked (jointEdges s) (s.1+1) y))) = _
    rw [jointEdges_entering, jointEdges_entering, hB]
    exact hh _ _ hxy
  · intro h h' i _ _ _
    exact sharedFace_zero (physical_joint_shared u₀ u₁ u₂ hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂ χ ha
      s (joinWords (r h) (v i)) (joinWords (r h') (v i)))
  · intro h i i' _ _ _
    exact physical_joint_shared u₀ u₁ u₂ hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂ χ ha
      s (joinWords (r h) (v i)) (joinWords (r h) (v i'))

end
end GrahamR
