import GrahamR.PrefixLayout
import GrahamR.RefinedSlots

namespace GrahamR
open Graham
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem filter_equiv_card_7997 {X Y : Type*} [Fintype X] [Fintype Y]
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
structure PhysicalSlotRealization7997 {l₀ l₁ l₂ : ℕ}
    {u : Fin 4 → Vertex l₀} {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3)) (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    {χ : Vertex (((Refined7997.p+l₀)+l₁)+l₂) → Vertex (((Refined7997.p+l₀)+l₁)+l₂) → Bool}
    (hs : SymColor χ) (hn : ¬ HasMonoRect χ) where
  events : (g : SlotEvent) → PhysicalEvent
    (2^(Refined7997.p-(Refined7997.row g).b)) (2^(Refined7997.row g).b)
    (Refined7997.row g).t (Refined7997.row g).d
  agrees : ∀ (x : Vertex Refined7997.p) (g : SlotEvent),
    (events g).active
      (((prefixLayoutAt Refined7997.p (Refined7997.row g).b (Refined7997.row_ok g).2.1).symm x).1)
      (((prefixLayoutAt Refined7997.p (Refined7997.row g).b (Refined7997.row_ok g).2.1).symm x).2) =
      slotActive (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn x) g

/-- Once each slot is realized, the weighted cover contradicts the integer budget. -/
theorem physical_slots_impossible_7997 {l₀ l₁ l₂ : ℕ}
    {u : Fin 4 → Vertex l₀} {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3)) (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    {χ : Vertex (((Refined7997.p+l₀)+l₁)+l₂) → Vertex (((Refined7997.p+l₀)+l₁)+l₂) → Bool}
    (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (ha : ∀ x y, LabelAlignment (crossLabelColour u v w χ x y))
    (r : PhysicalSlotRealization7997 hu hv hw h₀ h₁ h₂ hs hn)
    (hcost : (∑ g : SlotEvent, (Refined7997.row g).c) = Refined7997.cost) : False := by
  classical
  let layout (g : SlotEvent) := recordPrefixLayout Refined7997.p (Refined7997.row g).b
    (Refined7997.row_ok g).2.1
  let bad := fun z => physicalSlotBad hu hv hw h₀ h₁ h₂ hs hn (vertexFin Refined7997.p z)
  have hb : (Finset.univ.filter fun z => bad z = true).card ≤ budgetK := by
    change (Finset.univ.filter fun z =>
      physicalSlotBad hu hv hw h₀ h₁ h₂ hs hn (vertexFin Refined7997.p z) = true).card ≤ budgetK
    rw [filter_equiv_card_7997]
    exact physicalSlotBad_bound hu hv hw h₀ h₁ h₂ hs hn ha
  have hc : ∀ z, budgetL ≤ (if bad z then budgetL else 0) +
      ∑ g : SlotEvent, if (r.events g).active ((layout g).symm z).1 ((layout g).symm z).2
        then 1 else 0 := by
    intro z
    have hh := physicalSlotCover hu hv hw h₀ h₁ h₂ hs hn ha (vertexFin Refined7997.p z)
    have he (g : SlotEvent) :
        (r.events g).active ((layout g).symm z).1 ((layout g).symm z).2 =
          slotActive (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn (vertexFin Refined7997.p z)) g := by
      have he' : (prefixLayoutAt Refined7997.p (Refined7997.row g).b (Refined7997.row_ok g).2.1).symm
          (vertexFin Refined7997.p z) = (layout g).symm z := by
        apply (prefixLayoutAt Refined7997.p (Refined7997.row g).b (Refined7997.row_ok g).2.1).injective
        rw [Equiv.apply_symm_apply]
        change vertexFin Refined7997.p z = prefixLayoutAt Refined7997.p (Refined7997.row g).b
          (Refined7997.row_ok g).2.1 ((layout g).symm z)
        rw [← recordPrefixLayout_vertex]
        exact congrArg (vertexFin Refined7997.p) ((layout g).apply_symm_apply z).symm
      rw [← he']
      exact r.agrees _ _
    simp_rw [he]
    exact hh
  let w' := physicalPairRecords Refined7997.row bad layout r.events hb hc
  apply w'.toRecordCertificate.toGrid.impossible (fun g => Refined7997.row_ok g)
    (S := scale) rfl
  rw [hcost]
  exact Refined7997.strict

end
end GrahamR
