import GrahamR.AtlasEvents

namespace GrahamR
open Graham
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev SlotEvent := (CheapEvent × Fin 15) ⊕ MarkEvent

def slotActive {col : Fin 3 → Fin 6 → Bool} (code : AtlasCodes col) : SlotEvent → Bool :=
  Sum.elim (fun e => cheapActive code e.1) (markActive code)

theorem slotActive_sum {col : Fin 3 → Fin 6 → Bool} (code : AtlasCodes col) :
    (∑ g : SlotEvent, if slotActive code g then 1 else 0) =
      15 * (Finset.univ.filter fun e => cheapActive code e = true).card +
        (Finset.univ.filter fun m => markActive code m = true).card :=
  atlas_incidence_count (cheapActive code) (markActive code)

section
variable {p l₀ l₁ l₂ : ℕ}
variable {u : Fin 4 → Vertex l₀} {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
variable (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
variable (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
  (h₁ : Rect (v 0) (v 1) (v 2) (v 3)) (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
variable {χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool}
variable (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
variable (ha : ∀ x y, LabelAlignment (crossLabelColour u v w χ x y))
include hu hv hw h₀ h₁ h₂ hs hn

def physicalSlotCode (x : Vertex p) :
    AtlasCodes (physicalAxisColours (labelColour u v w χ x)) :=
  fun j t => rawCode (1024 + (atlasCode _ (physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn x) j t).val)

def physicalSlotBad (x : Vertex p) : Bool :=
  atlasExceptional (fun x => labelColour u v w χ x) (physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn) x

include ha

theorem physicalSlotBad_bound :
    (Finset.univ.filter fun x => physicalSlotBad hu hv hw h₀ h₁ h₂ hs hn x = true).card ≤ 1327104 :=
  atlasExceptional_bound (fun x => labelColour u v w χ x) (physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn)

theorem physicalSlotCover (x : Vertex p) :
    15 ≤ (if physicalSlotBad hu hv hw h₀ h₁ h₂ hs hn x then 15 else 0) +
      ∑ g : SlotEvent, if slotActive (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn x) g then 1 else 0 := by
  classical
  cases hx : physicalSlotBad hu hv hw h₀ h₁ h₂ hs hn x
  · obtain ⟨a,ha',hf⟩ := physical_atlas_cycle hu hv hw h₀ h₁ h₂ hs hn ha x hx
    have hh := atlas_slots_cover _ (physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn x)
      (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn x) a ha' hf
    rw [slotActive_sum]
    simpa only [hx, Bool.false_eq_true, ↓reduceIte, zero_add] using hh
  · simp only [hx, ↓reduceIte]
    omega

end
end
end GrahamR
