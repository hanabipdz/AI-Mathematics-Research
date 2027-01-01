import GrahamR.RowIndex
import GrahamR.CycleCoverage
import GrahamR.Tower
import GrahamR.TableSelection

namespace GrahamR
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000


-- Seal the large list so kernel conversion does not expand its 432 rows.
@[irreducible] def verifiedRows : List BudgetRow := budgetRows

theorem verifiedRows_eq : verifiedRows = budgetRows := by unfold verifiedRows; rfl

abbrev BudgetIndex := RowIndex verifiedRows

def budgetRow (i : BudgetIndex) : BudgetRow := rowOf verifiedRows i

theorem budgetIndex_ok (i : BudgetIndex) : RowOK budgetP (budgetRow i) := by
  have h : ∀ r ∈ verifiedRows, RowOK budgetP r := by
    rw [verifiedRows_eq]
    exact budget_rows_ok
  exact h _ (List.get_mem _ _)

theorem budgetIndex_cost : (∑ i : BudgetIndex, (budgetRow i).c) = budgetCost := by
  calc
    _ = (verifiedRows.map fun r => r.m * r.c).sum := rowIndex_cost _
    _ = _ := by rw [verifiedRows_eq]; rfl

/-- A record assignment distinguishes all rows in which a fixed
    t-subset has the indicated event. Its alphabet has at most D entries
    for each unordered column pair. -/
structure RecordCertificate {G : Type*} [Fintype G] (p L K : ℕ)
    (row : G → BudgetRow) where
  active : Fin (2^p) → G → Bool
  bad : Fin (2^p) → Bool
  layout : (g : G) → Fin (2^(p-(row g).b)) × Fin (2^(row g).b) ≃ Fin (2^p)
  badBound : (Finset.univ.filter fun x => bad x = true).card ≤ K
  record : (g : G) → (s : Finset (Fin (2^(row g).b))) → s.card = (row g).t →
    {x : Fin (2^(p-(row g).b)) // ∀ i ∈ s, active (layout g (x,i)) g = true} →
    PairIndex (row g).t → Fin (row g).d
  separates : ∀ g s h, Function.Injective (record g s h)
  cover : ∀ x, L ≤ (if bad x then L else 0) +
    ∑ g : G, if active x g then 1 else 0

noncomputable section
attribute [local instance] Classical.propDecidable

def RecordCertificate.toGrid {G : Type*} [Fintype G] {p L K : ℕ}
    {row : G → BudgetRow} (w : RecordCertificate p L K row) :
    GridCertificate p L K row := by
  classical
  refine ⟨w.active, w.bad, w.layout, w.badBound, ?_, w.cover⟩
  intro g s hs
  have hh := Fintype.card_le_of_injective (w.record g s hs) (w.separates g s hs)
  have he : Fintype.card (PairIndex (row g).t → Fin (row g).d) =
      (row g).d ^ (row g).t.choose 2 := by
    rw [Fintype.card_fun, Fintype.card_fin, pairIndex_card]
  rw [he, Fintype.card_subtype] at hh
  exact hh

theorem budget_records_impossible
    (w : RecordCertificate budgetP budgetL budgetK budgetRow) : False := by
  apply w.toGrid.impossible (fun i => budgetIndex_ok i) (S := scale) rfl
  rw [budgetIndex_cost]
  exact budget_strict

/-- The remaining geometric obligation is the construction of these
    separating records from a selected stable configuration. -/
def RecordReduction : Prop :=
  ∀ χ : Vertex (dimension budgetP) → Vertex (dimension budgetP) → Bool,
    SymColor χ → ¬ HasMonoRect χ →
      Nonempty (RecordCertificate budgetP budgetL budgetK budgetRow)

theorem forces_of_recordReduction (h : RecordReduction) : Forces (dimension budgetP) := by
  classical
  intro χ hs
  apply (monoPlane_iff_monoRect hs).mpr
  by_contra hn
  obtain ⟨w⟩ := h χ hs hn
  exact budget_records_impossible w

theorem bound_of_recordReduction (h : RecordReduction) : Nstar < tower 3 16009 :=
  nstar_of_forces (forces_of_recordReduction h)

end
end GrahamR
