import GrahamR.Extraction
import GrahamR.CycleCoverage

namespace GrahamR
open Graham
set_option maxHeartbeats 1000000
set_option trace.profiler true

def InternalTable {p n : ℕ} (E : TailEmbedding p n)
    (χ : Vertex n → Vertex n → Bool) (x : Vertex p) (g : ℕ) : Prop :=
  ∀ u v : Tail, u ≠ v →
    χ (E.point x u) (E.point x v) = baseColor g (diff u v)

theorem layer_tail_ne {a b : Vertex 4} (hab : a ≠ b) (hs : a 3 = b 3) :
    tailOf (by decide : 3 ≤ 4) a ≠ tailOf (by decide : 3 ≤ 4) b := by
  intro ht
  apply hab
  rw [← layerVertex_eta a, ← layerVertex_eta b, ht, hs]

/-- Two occurrences of the same internal table supply the four-cube
    needed to obtain a feasible cross-layer profile. -/
theorem TailEmbedding.layer_good_of_tables {p n : ℕ} (E : TailEmbedding p n)
    (χ : Vertex n → Vertex n → Bool) (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (ht : E.Stable χ) {x y : Vertex p} (hxy : x ≠ y) {g : ℕ}
    (hx : InternalTable E χ x g) (hy : InternalTable E χ y g) :
    GoodProfile g (extractedProfile χ (E.layer x y)) := by
  apply E.layer_good χ hs hn ht hxy g
  intro a b he hab
  have hd := layer_tail_ne hab he
  cases ha : a 3 <;> cases hb : b 3
  · simpa only [TailEmbedding.layer, layerPoint, ha, hb, Bool.false_eq_true, ↓reduceIte]
      using hx _ _ hd
  · exact (Bool.noConfusion (ha.symm.trans (he.trans hb)))
  · exact (Bool.noConfusion (hb.symm.trans (he.symm.trans ha)))
  · simpa only [TailEmbedding.layer, layerPoint, ha, hb, ↓reduceIte]
      using hy _ _ hd

end GrahamR
