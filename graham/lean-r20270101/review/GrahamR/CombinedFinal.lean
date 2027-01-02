import GrahamR.CompactFinal
import GrahamR.YounLower
namespace GrahamR
open Graham

/-- The thirteen-dimensional avoidance colouring gives the lower bound. -/
theorem nstar_ge_fourteen : 14 ≤ Nstar := by
  have hex : ∃ n, Forces n :=
    ⟨dimension CompactData.p, CompactResult.compact_forces_dimension⟩
  have hm : Forces Nstar := Nat.sInf_mem hex
  by_contra! hh
  have hle : Nstar ≤ 13 := by omega
  exact Youn2026.not_forces (GeometricInterface.forces_mono hle hm)

/-- The resulting interval for the least forcing dimension. -/
theorem combined_bounds : 14 ≤ Nstar ∧ Nstar < tower 3 36249 :=
  ⟨nstar_ge_fourteen, CompactResult.compact_upper_bound⟩
end GrahamR
