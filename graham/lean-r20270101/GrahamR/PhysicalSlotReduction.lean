import GrahamR.PrefixLayout
import GrahamR.EventRowsData

namespace GrahamR
open Graham
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem filter_equiv_card {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → Bool) :
    (Finset.univ.filter fun x => f (e x) = true).card =
      (Finset.univ.filter fun y => f y = true).card := by
  classical
  have h := Fintype.card_congr
    (Equiv.subtypeEquiv e (p := fun x => f (e x) = true) (q := fun y => f y = true)
      (fun _ => Iff.rfl))
  simpa only [Fintype.card_subtype] using h

/-- Physical events in the canonical prefix layouts, with the slot activations
    obtained from the actual colouring. -/
structure PhysicalSlotRealization {l₀ l₁ l₂ : ℕ}
    {u : Fin 4 → Vertex l₀} {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3)) (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    {χ : Vertex (((budgetP+l₀)+l₁)+l₂) → Vertex (((budgetP+l₀)+l₁)+l₂) → Bool}
    (hs : SymColor χ) (hn : ¬ HasMonoRect χ) where
  events : (g : SlotEvent) → PhysicalEvent
    (2^(budgetP-(slotBudgetRow g).b)) (2^(slotBudgetRow g).b)
    (slotBudgetRow g).t (slotBudgetRow g).d
  agrees : ∀ (x : Vertex budgetP) (g : SlotEvent),
    (events g).active
      (((prefixLayoutAt budgetP (slotBudgetRow g).b (slotBudgetRow_ok g).2.1).symm x).1)
      (((prefixLayoutAt budgetP (slotBudgetRow g).b (slotBudgetRow_ok g).2.1).symm x).2) =
      slotActive (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn x) g

/-- Once each slot is realized, the weighted cover contradicts the integer budget. -/
theorem physical_slots_impossible {l₀ l₁ l₂ : ℕ}
    {u : Fin 4 → Vertex l₀} {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3)) (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    {χ : Vertex (((budgetP+l₀)+l₁)+l₂) → Vertex (((budgetP+l₀)+l₁)+l₂) → Bool}
    (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (ha : ∀ x y, LabelAlignment (crossLabelColour u v w χ x y))
    (r : PhysicalSlotRealization hu hv hw h₀ h₁ h₂ hs hn)
    (hcost : (∑ g : SlotEvent, (slotBudgetRow g).c) = budgetCost) : False := by
  classical
  let layout (g : SlotEvent) := recordPrefixLayout budgetP (slotBudgetRow g).b
    (slotBudgetRow_ok g).2.1
  let bad := fun z => physicalSlotBad hu hv hw h₀ h₁ h₂ hs hn (vertexFin budgetP z)
  have hb : (Finset.univ.filter fun z => bad z = true).card ≤ budgetK := by
    change (Finset.univ.filter fun z =>
      physicalSlotBad hu hv hw h₀ h₁ h₂ hs hn (vertexFin budgetP z) = true).card ≤ budgetK
    rw [filter_equiv_card]
    exact physicalSlotBad_bound hu hv hw h₀ h₁ h₂ hs hn ha
  have hc : ∀ z, budgetL ≤ (if bad z then budgetL else 0) +
      ∑ g : SlotEvent, if (r.events g).active ((layout g).symm z).1 ((layout g).symm z).2
        then 1 else 0 := by
    intro z
    have hh := physicalSlotCover hu hv hw h₀ h₁ h₂ hs hn ha (vertexFin budgetP z)
    have he (g : SlotEvent) :
        (r.events g).active ((layout g).symm z).1 ((layout g).symm z).2 =
          slotActive (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn (vertexFin budgetP z)) g := by
      have he' : (prefixLayoutAt budgetP (slotBudgetRow g).b (slotBudgetRow_ok g).2.1).symm
          (vertexFin budgetP z) = (layout g).symm z := by
        apply (prefixLayoutAt budgetP (slotBudgetRow g).b (slotBudgetRow_ok g).2.1).injective
        rw [Equiv.apply_symm_apply]
        change vertexFin budgetP z = prefixLayoutAt budgetP (slotBudgetRow g).b
          (slotBudgetRow_ok g).2.1 ((layout g).symm z)
        rw [← recordPrefixLayout_vertex]
        exact congrArg (vertexFin budgetP) ((layout g).apply_symm_apply z).symm
      rw [← he']
      exact r.agrees _ _
    simp_rw [he]
    exact hh
  let w' := physicalPairRecords slotBudgetRow bad layout r.events hb hc
  apply w'.toRecordCertificate.toGrid.impossible (fun g => slotBudgetRow_ok g)
    (S := scale) rfl
  rw [hcost]
  exact budget_strict

end
end GrahamR
