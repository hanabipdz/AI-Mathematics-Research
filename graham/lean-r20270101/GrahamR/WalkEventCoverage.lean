import GrahamR.EventAssembly
import GrahamR.WalkCover

namespace GrahamR
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A walk certificate for the active events at a nonexceptional prefix.
    The two embeddings record distinct occurrences in the global event list. -/
structure PrefixWalk (G : Type*) [Fintype G] (active : G → Bool) where
  col : Fin 3 → Fin 6 → Bool
  both : BothColours col
  mark : (j : Fin 6) → Triple col j → Bool
  node : Choices col → Fin 6 → CycleNode
  face : ∀ q j (i : Fin 2), (cycleSwapRaw (cycleCode (node q j))).testBit
    (faceIndex i).val = !((cycleCode (node q (j+1))).testBit (faceIndex i).val)
  marks : ∀ q j, cycleMark (node q j) = mark j ((choiceSplit col j) q).1
  blockedEvents : (∃ q j, BlockedStep (node q j) (node q (j+1))) →
    Fin 15 ↪ {g : G // active g = true}
  markedEvents : (Σ j : Fin 6, {t : Triple col j // mark j t = true}) ↪
    {g : G // active g = true}

theorem PrefixWalk.cover {G : Type*} [Fintype G] {active : G → Bool}
    (w : PrefixWalk G active) : 15 ≤ (Finset.univ.filter fun g => active g = true).card := by
  classical
  have hb : (∃ q j, BlockedStep (w.node q j) (w.node q (j+1))) →
      15 ≤ (Finset.univ.filter fun g => active g = true).card := by
    intro h
    have hh := Fintype.card_le_of_injective (w.blockedEvents h) (w.blockedEvents h).injective
    simpa only [Fintype.card_fin, Fintype.card_subtype] using hh
  have hm : (∑ j : Fin 6, (Finset.univ.filter fun t => w.mark j t = true).card) ≤
      (Finset.univ.filter fun g => active g = true).card := by
    have hh := Fintype.card_le_of_injective w.markedEvents w.markedEvents.injective
    simpa only [Fintype.card_sigma, Fintype.card_subtype] using hh
  exact walk_covers w.col w.both w.mark w.node w.face w.marks _ hb hm

/-- Prefixes with a physical walk contribute at least fifteen events. -/
theorem cover_of_prefix_walks {X G : Type*} [Fintype G]
    (active : X → G → Bool) (bad : X → Bool)
    (walk : ∀ x, bad x = false → PrefixWalk G (active x)) :
    ∀ x, 15 ≤ (if bad x then 15 else 0) +
      ∑ g : G, if active x g then 1 else 0 := by
  classical
  intro x
  cases hx : bad x
  · have hh := (walk x hx).cover
    simpa only [hx, Bool.false_eq_true, ↓reduceIte, zero_add, Finset.card_filter] using hh
  · simp [hx]

/-- All data needed to discharge the global budget for a selected colouring. -/
structure WalkEventCertificate where
  bad : Fin (2^budgetP) → Bool
  layout : (g : BudgetIndex) → Fin (2^(budgetP-(budgetRow g).b)) ×
    Fin (2^(budgetRow g).b) ≃ Fin (2^budgetP)
  events : (g : BudgetIndex) → PhysicalEvent (2^(budgetP-(budgetRow g).b))
    (2^(budgetRow g).b) (budgetRow g).t (budgetRow g).d
  badBound : (Finset.univ.filter fun x => bad x = true).card ≤ budgetK
  walk : ∀ x, bad x = false → PrefixWalk BudgetIndex
    (fun g => (events g).active ((layout g).symm x).1 ((layout g).symm x).2)

theorem WalkEventCertificate.impossible (w : WalkEventCertificate) : False := by
  have hc := cover_of_prefix_walks
    (fun x g => (w.events g).active ((w.layout g).symm x).1 ((w.layout g).symm x).2)
    w.bad w.walk
  exact budget_impossible_of_physical_events w.bad w.layout w.events w.badBound hc

def WalkEventReduction : Prop :=
  ∀ χ : Vertex (dimension budgetP) → Vertex (dimension budgetP) → Bool,
    SymColor χ → ¬ HasMonoRect χ → Nonempty WalkEventCertificate

theorem forces_of_walk_event_reduction (h : WalkEventReduction) : Forces (dimension budgetP) := by
  classical
  intro χ hs
  apply (monoPlane_iff_monoRect hs).mpr
  by_contra hn
  obtain ⟨w⟩ := h χ hs hn
  exact w.impossible

theorem bound_of_walk_event_reduction (h : WalkEventReduction) : Nstar < tower 3 16009 :=
  nstar_of_forces (forces_of_walk_event_reduction h)

end
end GrahamR
