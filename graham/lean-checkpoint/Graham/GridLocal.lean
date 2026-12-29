import Graham.GridGeometry
import Graham.SliceExtraction

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Graham

def fiveColour {l b : ℕ} (co : WordCoordinates (l+b)) (s : ChoiceWords (l+b))
    (z : TailPick) (x y : Vertex l) (u v : Vertex b)
    (χ : Vertex (after (l+b) 3) → Vertex (after (l+b) 3) → Bool) :
    Vertex 5 → Vertex 5 → Bool :=
  fun a b => χ (fivePoint co s z x y u v a) (fivePoint co s z x y u v b)

/-- A physical five-cube gives a local certificate and its actual horizontal
    profiles, provided its edge colours respect the source keys. -/
theorem fivePoint_local {l b : ℕ} (co : WordCoordinates (l+b)) (s : ChoiceWords (l+b))
    (z : TailPick) (hs : ∀ i, Function.Injective (s i))
    (hz : ∀ i, Function.Injective (z i))
    {x y : Vertex l} {u v : Vertex b} (hxy : x ≠ y) (huv : u ≠ v)
    (χ : Vertex (after (l+b) 3) → Vertex (after (l+b) 3) → Bool)
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (g m : ℕ)
    (hk : ∀ a b c d, key5 m a b = key5 m c d →
      fiveColour co s z x y u v χ a b = fiveColour co s z x y u v χ c d)
    (hb : ∀ i : Fin 13, ∀ a b, key5 m a b = .internal (baseDirs.getD i.val 0) →
      fiveColour co s z x y u v χ a b = baseBit g i.val) :
    ∃ f : EdgeKey → Bool, Local5 g m f ∧
      ∀ k, horizontalProfile f k = sliceProfile (fiveColour co s z x y u v χ) k := by
  have hs' : SymColor (fiveColour co s z x y u v χ) := fun a b => hc _ _
  have hn' : ¬ HasMonoRect (fiveColour co s z x y u v χ) := by
    rintro ⟨a,b,c,d,hr,hm⟩
    exact hn ⟨_,_,_,_,fivePoint_rect co s z hs hz hxy huv hr,hm⟩
  exact local5_with_profiles g m _ hs' hk hb hn'

end Graham
