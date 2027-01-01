import GrahamR.PhysicalJoint
import Graham.CapacityFinal

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The verified one-sided bound for code 1902, applied to a physical family. -/
theorem physical_capacity_1902 {l b n t : ℕ} (E : TailEmbedding (l+b) n)
    {x y : Vertex l} (hxy : x ≠ y) (u : Fin t → Vertex b)
    (hu : Function.Injective u) (χ : Vertex n → Vertex n → Bool)
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (hst : E.Stable χ)
    (hi : ∀ i (r : Bool) (a c : Tail), a ≠ c →
      χ (E.point (if r then familyRight y u i else familyLeft x u i) a)
        (E.point (if r then familyRight y u i else familyLeft x u i) c) =
        baseColor capacityBase.g (diff a c))
    (hv : ∀ i j, i < j → VerticalAgreement capacityBase.compareMask
      (fiveColour E x y (u i) (u j) χ)) :
    (Finset.univ.filter fun i =>
      extractedProfile χ (E.layer (familyLeft x u i) (familyRight y u i)) 26 = true).card ≤ 4 := by
  exact physical_family_side_capacity E hxy u hu χ hc hn hst capacityBase
    capacity_final_bound hi hv

end GrahamR
