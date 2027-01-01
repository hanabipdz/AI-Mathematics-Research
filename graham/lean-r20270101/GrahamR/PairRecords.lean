import GrahamR.BudgetAssembly
import Mathlib.Data.Finset.Sort

namespace GrahamR
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

/-- Pair labels in a row suffice to distinguish two rows of a fixed
    active column set. The labels may be chosen separately for each event. -/
structure PairRecords {G : Type*} [Fintype G] (p L K : ℕ)
    (row : G → BudgetRow) where
  active : Fin (2^p) → G → Bool
  bad : Fin (2^p) → Bool
  layout : (g : G) → Fin (2^(p-(row g).b)) × Fin (2^(row g).b) ≃ Fin (2^p)
  badBound : (Finset.univ.filter fun x => bad x = true).card ≤ K
  cover : ∀ x, L ≤ (if bad x then L else 0) +
    ∑ g : G, if active x g then 1 else 0
  label : (g : G) → Fin (2^(p-(row g).b)) → Fin (2^(row g).b) →
    Fin (2^(row g).b) → Fin (row g).d
  separates : ∀ g (s : Finset (Fin (2^(row g).b))), s.card = (row g).t →
    ∀ (h h' : Fin (2^(p-(row g).b))),
      (∀ i ∈ s, active (layout g (h,i)) g = true) →
      (∀ i ∈ s, active (layout g (h',i)) g = true) →
      (∀ i ∈ s, ∀ j ∈ s, i < j → label g h i j = label g h' i j) → h = h'

/-- Turn pair labels into the record required by the global counting theorem. -/
def PairRecords.toRecordCertificate {G : Type*} [Fintype G] {p L K : ℕ}
    {row : G → BudgetRow} (w : PairRecords p L K row) :
    RecordCertificate p L K row := by
  classical
  let e (g : G) (s : Finset (Fin (2^(row g).b))) (hs : s.card = (row g).t) :
      Fin (row g).t ↪o Fin (2^(row g).b) := s.orderEmbOfFin hs
  refine ⟨w.active, w.bad, w.layout, w.badBound, ?_, ?_, w.cover⟩
  · intro g s hs h ij
    exact w.label g h.val (e g s hs ij.val.1) (e g s hs ij.val.2)
  · intro g s hs h h' he
    apply Subtype.ext
    apply w.separates g s hs h.val h'.val h.property h'.property
    intro i hi j hj hij
    have hir : ∃ a : Fin (row g).t, e g s hs a = i := by
      have hh : i ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]
        exact hi
      exact hh
    have hjr : ∃ a : Fin (row g).t, e g s hs a = j := by
      have hh : j ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]
        exact hj
      exact hh
    obtain ⟨a, rfl⟩ := hir
    obtain ⟨b, rfl⟩ := hjr
    have hab : a < b := (e g s hs).lt_iff_lt.mp hij
    exact congrFun he ⟨(a,b),hab⟩

theorem PairRecords.impossible (w : PairRecords budgetP budgetL budgetK budgetRow) :
    False := budget_records_impossible w.toRecordCertificate

end
end GrahamR
