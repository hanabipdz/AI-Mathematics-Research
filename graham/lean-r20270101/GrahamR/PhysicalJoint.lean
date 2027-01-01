import GrahamR.PhysicalRecords

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem physicalFamily_good {l b n t : ℕ} {E : TailEmbedding (l+b) n}
    {x y : Vertex l} (hxy : x ≠ y) {χ : Vertex n → Vertex n → Bool}
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (hst : E.Stable χ) {B : BaseData}
    {H : Fin t → Profile} (w : PhysicalFamily E x y χ B H) :
    ∀ i, GoodProfile B.g (H i) := by
  intro i
  rw [w.profiles i]
  exact family_good E hxy w.u χ hc hn hst B.g w.internal i

theorem physicalFamily_compatible {l b n t : ℕ} {E : TailEmbedding (l+b) n}
    {x y : Vertex l} (hxy : x ≠ y) {χ : Vertex n → Vertex n → Bool}
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (hst : E.Stable χ) {B : BaseData}
    {H : Fin t → Profile} (w : PhysicalFamily E x y χ B H) :
    ∀ i j, i < j → PairCompatible B (H i) (H j) := by
  intro i j hij
  rw [w.profiles i, w.profiles j]
  exact family_compatible E hxy w.u w.inj χ hc hn hst B w.internal w.vertical i j hij

/-- Opposite central colours allow two physical families to use the
    one-sided capacities together. -/
theorem physical_joint_record_injective {l b n l' b' n' t u v : ℕ} {X R : Type*}
    (E : TailEmbedding (l+b) n) (E' : TailEmbedding (l'+b') n')
    {x y : Vertex l} {x' y' : Vertex l'} (hxy : x ≠ y) (hxy' : x' ≠ y')
    {χ : Vertex n → Vertex n → Bool} {χ' : Vertex n' → Vertex n' → Bool}
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (hst : E.Stable χ)
    (hc' : SymColor χ') (hn' : ¬ HasMonoRect χ') (hst' : E'.Stable χ')
    (A B : BaseData) (ha : LocalBound A true u) (hb : LocalBound B true v)
    (ht : u + v < t) (H K : X → Fin t → Profile)
    (hf : ∀ a i, H a i 26 = !(K a i 26)) (record : X → R)
    (hw : ∀ a b, a ≠ b → record a = record b →
      Nonempty (PhysicalFamily E x y χ A (H a) × PhysicalFamily E' x' y' χ' B (K a))) :
    Function.Injective record := by
  intro a b he
  by_contra hab
  obtain ⟨w,w'⟩ := (hw a b hab he).some
  have hh := joint_capacity ha hb (H a) (K a)
    (physicalFamily_good hxy hc hn hst w) (physicalFamily_good hxy' hc' hn' hst' w')
    (hf a) (physicalFamily_compatible hxy hc hn hst w)
    (physicalFamily_compatible hxy' hc' hn' hst' w')
  omega

end GrahamR
