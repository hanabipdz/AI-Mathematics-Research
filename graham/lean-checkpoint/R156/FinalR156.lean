import Graham.FinalR154
import Graham.TowerFacts

namespace Graham

/-- The integer bound obtained from the fully discharged R155 proof. -/
theorem nstar_integer_bound : Nstar < tower 3 34952 :=
  nstar_tower_bound policy_correct_fast raw_bounds_complete

/-- Comparison with Furukawa's published dimension bound. -/
theorem nstar_published_bound : Nstar < tower 16 1 :=
  Nat.lt_trans nstar_integer_bound
    (GrahamTowerFacts.comparison tower (fun _ => rfl) (fun _ _ => rfl))

#print axioms nstar_integer_bound
#print axioms nstar_published_bound
end Graham
