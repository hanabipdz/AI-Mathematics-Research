import GrahamR.PhysicalMasked
import GrahamR.CapacityRecords

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The two horizontal layers of the five-cube are the actual embedded
    four-cubes on the two prefix pairs. -/
theorem fivePoint_layerVertex {l b n : ℕ} (E : TailEmbedding (l+b) n)
    (x y : Vertex l) (u v : Vertex b) (w : Tail) (h s : Bool) :
    fivePoint E x y u v (layerVertex5 w h s) =
      E.layer (joinWords x (if s then v else u))
        (joinWords y (if s then v else u)) (layerVertex w h) := by
  rw [TailEmbedding.layer_vertex]
  have ht : tailOf (by decide : 3 ≤ 5) (layerVertex5 w h s) = w := by
    funext i
    fin_cases i <;> rfl
  change E.point (fivePrefix x y u v (layerVertex5 w h s))
    (tailOf (by decide : 3 ≤ 5) (layerVertex5 w h s)) = _
  rw [ht]
  cases h <;> cases s <;> rfl

theorem sliceProfile_fiveColour {l b n : ℕ} (E : TailEmbedding (l+b) n)
    (x y : Vertex l) (u v : Vertex b) (χ : Vertex n → Vertex n → Bool) (s : Bool) :
    sliceProfile (fiveColour E x y u v χ) s =
      extractedProfile χ (E.layer (joinWords x (if s then v else u))
        (joinWords y (if s then v else u))) := by
  funext i
  change χ (fivePoint E x y u v
      (layerVertex5 (minusTail (tailDirs.getD i.val 0)) false s))
    (fivePoint E x y u v
      (layerVertex5 (plusTail (tailDirs.getD i.val 0)) true s)) = _
  rw [fivePoint_layerVertex, fivePoint_layerVertex]
  rfl

/-- Physical internal normalization and agreement on the mask give the
    compatibility witness needed by the capacity argument. -/
theorem pairCompatible_of_physical {l b n : ℕ} (E : TailEmbedding (l+b) n)
    {x y : Vertex l} {u v : Vertex b} (hxy : x ≠ y) (huv : u ≠ v)
    (χ : Vertex n → Vertex n → Bool) (hc : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hst : E.Stable χ) (B : BaseData)
    (hi : ∀ (r s : Bool) (a b : Tail), a ≠ b →
      χ (E.point (joinWords (if r then y else x) (if s then v else u)) a)
        (E.point (joinWords (if r then y else x) (if s then v else u)) b) =
        baseColor B.g (diff a b))
    (hv : VerticalAgreement B.compareMask (fiveColour E x y u v χ)) :
    PairCompatible B
      (extractedProfile χ (E.layer (joinWords x u) (joinWords y u)))
      (extractedProfile χ (E.layer (joinWords x v) (joinWords y v))) := by
  obtain ⟨f,hf,hp⟩ := fivePoint_local_masked E hxy huv χ hc hn hst B.g B.compareMask hi hv
  refine ⟨f,hf,?_,?_⟩
  · exact (hp false).trans (sliceProfile_fiveColour E x y u v χ false)
  · exact (hp true).trans (sliceProfile_fiveColour E x y u v χ true)

end GrahamR
