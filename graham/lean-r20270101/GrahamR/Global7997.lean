import GrahamR.PhysicalSlotReduction7997
import GrahamR.SelectedContradiction

namespace GrahamR
open Graham
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def SlotGeometry7997 : Prop :=
  ∀ {l₀ l₁ l₂ : ℕ} (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁)
    (w : Fin 4 → Vertex l₂)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3)) (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (χ : Vertex (((Refined7997.p+l₀)+l₁)+l₂) → Vertex (((Refined7997.p+l₀)+l₁)+l₂) → Bool)
    (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (ha : ∀ x y, LabelAlignment (crossLabelColour u v w χ x y)),
      Nonempty (PhysicalSlotRealization7997 hu hv hw h₀ h₁ h₂ hs hn)

/-- Conditional refined bound after the slot realization and cost identity. -/
theorem bound7997_of_slots (h : SlotGeometry7997)
    (hc : (∑ g : SlotEvent, (Refined7997.row g).c) = Refined7997.cost) :
    Nstar < tower 3 16003 := by
  apply bound7997_of_forces
  change Forces (dimension Refined7997.p)
  apply forces_of_selected
  intro l₀ l₁ l₂ u v w χ hs hn ha hu hv hw h₀ h₁ h₂
  obtain ⟨r⟩ := h u v w hu hv hw h₀ h₁ h₂ χ hs hn ha
  exact physical_slots_impossible_7997 hu hv hw h₀ h₁ h₂ hs hn ha r hc

end GrahamR
