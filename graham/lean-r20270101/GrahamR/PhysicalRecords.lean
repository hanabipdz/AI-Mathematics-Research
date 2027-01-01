import GrahamR.PhysicalFamily

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Physical witnesses for one ordered list of profiles. -/
structure PhysicalFamily {l b n t : ℕ} (E : TailEmbedding (l+b) n)
    (x y : Vertex l) (χ : Vertex n → Vertex n → Bool) (B : BaseData)
    (H : Fin t → Profile) where
  u : Fin t → Vertex b
  inj : Function.Injective u
  profiles : ∀ i, H i = extractedProfile χ
    (E.layer (familyLeft x u i) (familyRight y u i))
  internal : ∀ i (r : Bool) (a c : Tail), a ≠ c →
    χ (E.point (if r then familyRight y u i else familyLeft x u i) a)
      (E.point (if r then familyRight y u i else familyLeft x u i) c) =
      baseColor B.g (diff a c)
  vertical : ∀ i j, i < j → VerticalAgreement B.compareMask
    (fiveColour E x y (u i) (u j) χ)

theorem physicalFamily_capacity {l b n t : ℕ} {E : TailEmbedding (l+b) n}
    {x y : Vertex l} (hxy : x ≠ y) {χ : Vertex n → Vertex n → Bool}
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (hst : E.Stable χ) {B : BaseData}
    {m : Bool → ℕ} (hm : ∀ e, LocalBound B e (m e))
    {H : Fin t → Profile} (w : PhysicalFamily E x y χ B H) :
    t ≤ m false + m true := by
  exact physical_family_capacity E hxy w.u w.inj χ hc hn hst B hm w.internal w.vertical

/-- A collision of records that produces a physical family contradicts
    the two local capacities when the family is larger than their sum. -/
theorem physical_record_injective {l b n t : ℕ} {X R : Type*}
    (E : TailEmbedding (l+b) n) {x y : Vertex l} (hxy : x ≠ y)
    {χ : Vertex n → Vertex n → Bool} (hc : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hst : E.Stable χ) (B : BaseData) {m : Bool → ℕ}
    (hm : ∀ e, LocalBound B e (m e)) (ht : m false + m true < t)
    (H : X → Fin t → Profile) (record : X → R)
    (hw : ∀ a b, a ≠ b → record a = record b → Nonempty (PhysicalFamily E x y χ B (H a))) :
    Function.Injective record := by
  intro a b he
  by_contra hab
  obtain ⟨w⟩ := hw a b hab he
  have hh := physicalFamily_capacity hxy hc hn hst hm w
  omega

end GrahamR
