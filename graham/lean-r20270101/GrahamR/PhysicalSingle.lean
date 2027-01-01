import GrahamR.PhysicalSlotInternal
import GrahamR.EventAssembly

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Realize a single slot on the original physical cube. The row and column
    injections choose a rectangular layout in the prefix coordinates. -/
def singleEvent_of_slot {H M l b l₀ l₁ l₂ d : ℕ}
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
    (j : Fin 6) (k : PhysicalTriple) (B : BaseData)
    (hg : 1024 ≤ B.g)
    (act : Fin H → Fin M → Bool)
    (hm : ∀ h i, act h i = true →
      MatchesSlot (physicalSlotCode hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂ hs hn (joinWords (r h) (v i)))
        j k (rawCode B.g))
    (C : BracketCover B.g B.compareMask) (hc : C.codes.card ≤ d) (hd : 0 < d) :
    SingleEvent H M l b ((((l+b)+l₀)+l₁)+l₂) d where
  E := physicalWalkEmbedding u₀ u₁ u₂ hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂ (keyEdges k) (keyEdges_distinct k) j
  r := r
  rinj := hr
  u := v
  uinj := hv
  chi := walkRecolor χ j
  sym := walkRecolor_sym hs j
  noRect := walkRecolor_noRect hn j
  stable := physicalWalkEmbedding_recolor_stable _
    χ (physicalWalkEmbedding_stable u₀ u₁ u₂ hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂ χ ha
      (keyEdges k) (keyEdges_distinct k) j) j
  base := B
  act := act
  internal := fun h i hi => physical_slot_internal hᵢ₀ hᵢ₁ hᵢ₂ h₀ h₁ h₂ hs hn ha
    (joinWords (r h) (v i)) j k B.g hg (hm h i hi)
  cover := C
  codeBound := hc
  dpos := hd

end
end GrahamR
