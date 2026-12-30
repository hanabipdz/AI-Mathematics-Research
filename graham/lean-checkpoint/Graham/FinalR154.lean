import Graham.Conditional
import Graham.CountingBase
import Graham.CapacityLinkFast
import Graham.PolicyNumbersCompact
import Graham.RawAxisChecks

set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Graham

theorem policy_correct_fast : PolicyCorrect :=
  ⟨policy_coverage.1, policy_coverage.2, policy_weight_groups_proved,
    policy_weight_counts_proved⟩

theorem raw_bounds_of_certified
    (h : ∀ b ∈ allBases, ∀ c ∈ b.covers, LocalBound b c.bit c.bound) :
    RawBounds := by
  intro a ha e m hc
  obtain ⟨b,hb,hbg,c,hc',hce,hcm⟩ := capacityFor_spec_fast a e m hc
  have hh := axisValid_of_checks (rawAxes_correct a ha)
  have hv : AxisValid b.g b.compareMask (rawModel a).g (rawModel a).compareMask
      (rawAxes a.code) := by
    rw [← representativeMask_correct b hb, hbg]
    exact hh
  have hl := h b hb c hc'
  rw [hce, hcm] at hl
  exact localBound_axis hv hl


theorem raw_bounds_complete : RawBounds :=
  raw_bounds_of_certified (fun b hb c hc => certified_local_bounds b hb c hc)

theorem nstar_real_tower_bound : (Nstar : ℝ) < realTower 4 (151/10) :=
  nstar_real_tower_bound_of policy_correct_fast raw_bounds_complete

#print axioms nstar_real_tower_bound
end Graham
