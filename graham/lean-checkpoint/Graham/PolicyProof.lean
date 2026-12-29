import Graham.PolicyWitnessCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Graham

/-- The policy has exactly one choice for every eligible pair, and every
    chosen mode has the required capacities and a compatible profile pair. -/
theorem policy_coverage :
    (∀ a ∈ rawBases, ∀ b ∈ rawBases, eligible a b →
      ∃! m : Mode, (a.code, b.code, m) ∈ policy) ∧
    (∀ a ∈ rawBases, ∀ b ∈ rawBases, ∀ m,
      (a.code, b.code, m) ∈ policy →
        eligible a b ∧ ∃ td, choiceValues m a b = some td) :=
  ⟨policy_unique_exists, fun _ ha _ hb _ hm => policy_entry_eligible ha hb hm⟩

end Graham
