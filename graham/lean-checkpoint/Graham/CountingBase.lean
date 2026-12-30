import Graham.ProjectionValues
import Graham.Arithmetic
import Graham.BudgetTypes
import Graham.LocalBounds
import Graham.Occupancy
import Graham.Data.Bases
import Graham.Data.Raw
import Graham.Data.Policy
import Graham.Data.Weights
import Graham.AllCover
import Graham.AllSemantic
import Graham.AllLRAT
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Graham

theorem all_corresponds : ∀ b ∈ allBases, Corresponds b :=
  all_corresponds_proved

theorem all_cover_correct : ∀ b ∈ allBases, ∀ c ∈ b.covers, CoverCorrect b c :=
  all_cover_proved

theorem certified_local_bounds (b : BaseData) (hb : b ∈ allBases)
    (c : Cover) (hc : c ∈ b.covers) : LocalBound b c.bit c.bound := by
  apply localBound_of_noDouble (all_cover_correct b hb c hc)
  intro j
  obtain ⟨ts,ht⟩ := all_lrat_proved b hb
  exact noDouble_of_lrat (all_corresponds b hb) ht hc j



end Graham
