import GrahamR.FiveCube
import Graham.SliceExtraction

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def fiveColour {l b n : ℕ} (E : TailEmbedding (l+b) n)
    (x y : Vertex l) (u v : Vertex b) (χ : Vertex n → Vertex n → Bool) :
    Vertex 5 → Vertex 5 → Bool :=
  fun a b => χ (fivePoint E x y u v a) (fivePoint E x y u v b)

/-- Extraction with the actual horizontal profiles of the embedded cube. -/
theorem fivePoint_local {l b n : ℕ} (E : TailEmbedding (l+b) n)
    {x y : Vertex l} {u v : Vertex b} (hxy : x ≠ y) (huv : u ≠ v)
    (χ : Vertex n → Vertex n → Bool) (hc : SymColor χ) (hn : ¬ HasMonoRect χ)
    (g m : ℕ)
    (hk : ∀ a b c d, key5 m a b = key5 m c d →
      fiveColour E x y u v χ a b = fiveColour E x y u v χ c d)
    (hb : ∀ i : Fin 13, ∀ a b, key5 m a b = .internal (baseDirs.getD i.val 0) →
      fiveColour E x y u v χ a b = baseBit g i.val) :
    ∃ f : EdgeKey → Bool, Local5 g m f ∧
      ∀ s, horizontalProfile f s = sliceProfile (fiveColour E x y u v χ) s := by
  have hs' : SymColor (fiveColour E x y u v χ) := fun a b => hc _ _
  have hn' : ¬ HasMonoRect (fiveColour E x y u v χ) := by
    rintro ⟨a,b,c,d,hr,hm⟩
    exact hn ⟨_,_,_,_,fivePoint_rect E hxy huv hr,hm⟩
  exact local5_with_profiles g m _ hs' hk hb hn'

end GrahamR
