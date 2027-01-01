import GrahamR.JointEvent
import GrahamR.PairRecords

namespace GrahamR
open Graham
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A single event with its physical witnesses and checked capacity. -/
structure SinglePackage (H M t d : ℕ) where
  l : ℕ
  b : ℕ
  n : ℕ
  event : SingleEvent H M l b n d
  cap : Bool → ℕ
  bound : ∀ e, LocalBound event.base e (cap e)
  maskBound : event.base.compareMask < 2^27
  large : cap false + cap true < t

/-- A joint event with opposite central colours. -/
structure JointPackage (H M t d : ℕ) where
  l : ℕ
  b : ℕ
  n : ℕ
  l' : ℕ
  b' : ℕ
  n' : ℕ
  event : JointEvent H M l b n l' b' n' d
  ma : ℕ
  mb : ℕ
  boundA : LocalBound event.A true ma
  boundB : LocalBound event.B true mb
  maskA : event.A.compareMask < 2^27
  maskB : event.B.compareMask < 2^27
  large : ma + mb < t

inductive PhysicalEvent (H M t d : ℕ)
  | single : SinglePackage H M t d → PhysicalEvent H M t d
  | joint : JointPackage H M t d → PhysicalEvent H M t d

namespace PhysicalEvent
variable {H M t d : ℕ}

def active : PhysicalEvent H M t d → Fin H → Fin M → Bool
  | .single w => w.event.act
  | .joint w => w.event.act

def label : PhysicalEvent H M t d → Fin H → Fin M → Fin M → Fin d
  | .single w => w.event.label
  | .joint w => w.event.label

theorem separates (w : PhysicalEvent H M t d) (s : Finset (Fin M)) (hs : s.card = t)
    (h h' : Fin H) (hh : ∀ i ∈ s, w.active h i = true)
    (hh' : ∀ i ∈ s, w.active h' i = true)
    (he : ∀ i ∈ s, ∀ j ∈ s, i < j → w.label h i j = w.label h' i j) : h = h' := by
  cases w with
  | single v => exact v.event.separates v.cap v.bound v.maskBound t v.large s hs h h' hh hh' he
  | joint v => exact v.event.separates v.ma v.mb v.boundA v.boundB v.maskA v.maskB
                      t v.large s hs h h' hh hh' he

end PhysicalEvent

/-- Assemble independently chosen physical events into the global counting
    certificate. The cover condition is the weighted walk's output. -/
def physicalPairRecords {G : Type*} [Fintype G] {p L K : ℕ}
    (row : G → BudgetRow) (bad : Fin (2^p) → Bool)
    (layout : (g : G) → Fin (2^(p-(row g).b)) × Fin (2^(row g).b) ≃ Fin (2^p))
    (events : (g : G) → PhysicalEvent (2^(p-(row g).b)) (2^(row g).b) (row g).t (row g).d)
    (hbad : (Finset.univ.filter fun x => bad x = true).card ≤ K)
    (hcover : ∀ x, L ≤ (if bad x then L else 0) +
      ∑ g : G, if (events g).active ((layout g).symm x).1 ((layout g).symm x).2 then 1 else 0) :
    PairRecords p L K row := by
  classical
  refine ⟨(fun x g => (events g).active ((layout g).symm x).1 ((layout g).symm x).2),
    bad, layout, hbad, hcover, ?_, ?_⟩
  · exact fun g => (events g).label
  · intro g s hs h h' hh hh' he
    apply (events g).separates s hs h h'
    · intro i hi
      simpa only [Equiv.symm_apply_apply] using hh i hi
    · intro i hi
      simpa only [Equiv.symm_apply_apply] using hh' i hi
    · exact he

theorem budget_impossible_of_physical_events
    (bad : Fin (2^budgetP) → Bool)
    (layout : (g : BudgetIndex) → Fin (2^(budgetP-(budgetRow g).b)) ×
      Fin (2^(budgetRow g).b) ≃ Fin (2^budgetP))
    (events : (g : BudgetIndex) → PhysicalEvent (2^(budgetP-(budgetRow g).b))
      (2^(budgetRow g).b) (budgetRow g).t (budgetRow g).d)
    (hbad : (Finset.univ.filter fun x => bad x = true).card ≤ budgetK)
    (hcover : ∀ x, budgetL ≤ (if bad x then budgetL else 0) +
      ∑ g : BudgetIndex, if (events g).active ((layout g).symm x).1 ((layout g).symm x).2
        then 1 else 0) : False :=
  (physicalPairRecords budgetRow bad layout events hbad hcover).impossible

end
end GrahamR
