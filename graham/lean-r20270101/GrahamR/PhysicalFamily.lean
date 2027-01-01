import GrahamR.PhysicalCompatibility

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A physical family indexed by the second prefix block. -/
def familyLeft {l b : ℕ} {I : Type*} (x : Vertex l) (u : I → Vertex b) (i : I) :
    Vertex (l+b) := joinWords x (u i)

def familyRight {l b : ℕ} {I : Type*} (y : Vertex l) (u : I → Vertex b) (i : I) :
    Vertex (l+b) := joinWords y (u i)

theorem family_good {l b n : ℕ} {I : Type*}
    (E : TailEmbedding (l+b) n) {x y : Vertex l} (hxy : x ≠ y)
    (u : I → Vertex b) (χ : Vertex n → Vertex n → Bool)
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (hst : E.Stable χ) (g : ℕ)
    (hi : ∀ i (r : Bool) (a c : Tail), a ≠ c →
      χ (E.point (if r then familyRight y u i else familyLeft x u i) a)
        (E.point (if r then familyRight y u i else familyLeft x u i) c) =
        baseColor g (diff a c)) (i : I) :
    GoodProfile g (extractedProfile χ (E.layer (familyLeft x u i) (familyRight y u i))) := by
  have h : familyLeft x u i ≠ familyRight y u i := by
    intro he
    exact hxy (joinWords_inj he).1
  apply E.layer_good χ hc hn hst h g
  intro a c hac hne
  have ht : tailOf (by decide : 3 ≤ 4) a ≠ tailOf (by decide : 3 ≤ 4) c := by
    intro he
    apply hne
    rw [← layerVertex_eta a, ← layerVertex_eta c, he, hac]
  change χ (E.point (if a 3 then familyRight y u i else familyLeft x u i) _)
      (E.point (if c 3 then familyRight y u i else familyLeft x u i) _) = _
  rw [← hac]
  exact hi i (a 3) _ _ ht

/-- Pairwise agreement on the selected vertical coordinates supplies all
    compatibility witnesses for this physical family. -/
theorem family_compatible {l b n t : ℕ} (E : TailEmbedding (l+b) n)
    {x y : Vertex l} (hxy : x ≠ y) (u : Fin t → Vertex b)
    (hu : Function.Injective u) (χ : Vertex n → Vertex n → Bool)
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (hst : E.Stable χ) (B : BaseData)
    (hi : ∀ i (r : Bool) (a c : Tail), a ≠ c →
      χ (E.point (if r then familyRight y u i else familyLeft x u i) a)
        (E.point (if r then familyRight y u i else familyLeft x u i) c) =
        baseColor B.g (diff a c))
    (hv : ∀ i j, i < j → VerticalAgreement B.compareMask
      (fiveColour E x y (u i) (u j) χ)) :
    ∀ i j, i < j → PairCompatible B
      (extractedProfile χ (E.layer (familyLeft x u i) (familyRight y u i)))
      (extractedProfile χ (E.layer (familyLeft x u j) (familyRight y u j))) := by
  intro i j hij
  apply pairCompatible_of_physical E hxy (hu.ne (ne_of_lt hij)) χ hc hn hst B _ (hv i j hij)
  intro r s a c hac
  cases s
  · cases r
    · exact hi i false a c hac
    · exact hi i true a c hac
  · cases r
    · exact hi j false a c hac
    · exact hi j true a c hac

theorem physical_family_capacity {l b n t : ℕ} (E : TailEmbedding (l+b) n)
    {x y : Vertex l} (hxy : x ≠ y) (u : Fin t → Vertex b)
    (hu : Function.Injective u) (χ : Vertex n → Vertex n → Bool)
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (hst : E.Stable χ) (B : BaseData)
    {m : Bool → ℕ} (hm : ∀ e, LocalBound B e (m e))
    (hi : ∀ i (r : Bool) (a c : Tail), a ≠ c →
      χ (E.point (if r then familyRight y u i else familyLeft x u i) a)
        (E.point (if r then familyRight y u i else familyLeft x u i) c) =
        baseColor B.g (diff a c))
    (hv : ∀ i j, i < j → VerticalAgreement B.compareMask
      (fiveColour E x y (u i) (u j) χ)) :
    t ≤ m false + m true := by
  exact compatible_capacity hm
    (fun i => extractedProfile χ (E.layer (familyLeft x u i) (familyRight y u i)))
    (family_good E hxy u χ hc hn hst B.g hi)
    (family_compatible E hxy u hu χ hc hn hst B hi hv)


/-- The one-colour version of the physical capacity bound. -/
theorem physical_family_side_capacity {l b n t : ℕ} (E : TailEmbedding (l+b) n)
    {x y : Vertex l} (hxy : x ≠ y) (u : Fin t → Vertex b)
    (hu : Function.Injective u) (χ : Vertex n → Vertex n → Bool)
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (hst : E.Stable χ) (B : BaseData)
    {e : Bool} {m : ℕ} (hm : LocalBound B e m)
    (hi : ∀ i (r : Bool) (a c : Tail), a ≠ c →
      χ (E.point (if r then familyRight y u i else familyLeft x u i) a)
        (E.point (if r then familyRight y u i else familyLeft x u i) c) =
        baseColor B.g (diff a c))
    (hv : ∀ i j, i < j → VerticalAgreement B.compareMask
      (fiveColour E x y (u i) (u j) χ)) :
    (Finset.univ.filter fun i =>
      extractedProfile χ (E.layer (familyLeft x u i) (familyRight y u i)) 26 = e).card ≤ m := by
  exact hm t
    (fun i => extractedProfile χ (E.layer (familyLeft x u i) (familyRight y u i)))
    (family_good E hxy u χ hc hn hst B.g hi)
    (family_compatible E hxy u hu χ hc hn hst B hi hv)

end GrahamR
