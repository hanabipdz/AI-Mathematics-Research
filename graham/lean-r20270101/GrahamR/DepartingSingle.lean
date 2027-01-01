import GrahamR.CycleBase

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A departing single slot reads its physical tail in swapped coordinates. -/
def departingEvent_of_slot {H M l b l₀ l₁ l₂ d : ℕ}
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
    (j : Fin 6) (k : PhysicalTriple) (a : CycleNode) (B : BaseData)
    (hB : B.g = nodeBase a) (act : Fin H → Fin M → Bool)
    (hm : ∀ h i, act h i = true →
      MatchesSlot (physicalSlotCode hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂ hs hn (joinWords (r h) (v i)))
        j k (rawCode (nodeBase (cycleSwap a))))
    (C : BracketCover B.g B.compareMask) (hc : C.codes.card ≤ d) (hd : 0 < d) :
    SingleEvent H M l b ((((l+b)+l₀)+l₁)+l₂) d := by
  let E := physicalWalkEmbedding (p := l+b) u₀ u₁ u₂ hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂
    (keyEdges k) (keyEdges_distinct k) j
  have he : E.Stable χ := physicalWalkEmbedding_stable u₀ u₁ u₂ hᵢ₀ hᵢ₁ hᵢ₂
    h₀ h₁ h₂ χ ha (keyEdges k) (keyEdges_distinct k) j
  refine ⟨swapEmbedding E, r, hr, v, hv, walkRecolor χ j, walkRecolor_sym hs j,
    walkRecolor_noRect hn j, swapEmbedding_stable E _
      (physicalWalkEmbedding_recolor_stable E χ he j), B, act, ?_, C, hc, hd⟩
  intro h i hi x y hxy
  have hh := physical_slot_internal hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂ hs hn ha
    (joinWords (r h) (v i)) j k (nodeBase (cycleSwap a)) (nodeBase_ge _)
    (by simpa only [nodeBase_code] using hm h i hi)
  change walkRecolor χ j (E.point _ (swapLast x)) (E.point _ (swapLast y)) = _
  rw [hB, ← nodeBase_swap_table a x y]
  apply hh
  intro h
  apply hxy
  funext z
  fin_cases z
  · exact congrFun h 0
  · exact congrFun h 2
  · exact congrFun h 1

end
end GrahamR
