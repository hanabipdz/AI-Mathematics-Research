import GrahamR.PhysicalExtraction
import Graham.VerticalProfile

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The masked version also requires agreement of the actual vertical
    profiles on the directions selected by the mask. -/
theorem fivePoint_local_masked {l b n : ℕ} (E : TailEmbedding (l+b) n)
    {x y : Vertex l} {u v : Vertex b} (hxy : x ≠ y) (huv : u ≠ v)
    (χ : Vertex n → Vertex n → Bool) (hc : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hst : E.Stable χ) (g m : ℕ)
    (hi : ∀ (r s : Bool) (a b : Tail), a ≠ b →
      χ (E.point (joinWords (if r then y else x) (if s then v else u)) a)
        (E.point (joinWords (if r then y else x) (if s then v else u)) b) =
        baseColor g (diff a b))
    (hv : VerticalAgreement m (fiveColour E x y u v χ)) :
    ∃ f : EdgeKey → Bool, Local5 g m f ∧
      ∀ s, horizontalProfile f s = sliceProfile (fiveColour E x y u v χ) s := by
  have hs' : SymColor (fiveColour E x y u v χ) := fun a b => hc _ _
  have hn' : ¬ HasMonoRect (fiveColour E x y u v χ) := by
    rintro ⟨a,b,c,d,hr,hm⟩
    exact hn ⟨_,_,_,_,fivePoint_rect E hxy huv hr,hm⟩
  apply local5_of_vertical g m _ hs' hn' _ (fiveColour_stable E x y u v χ hst) hv
  intro a b hab hp
  have ht : tailOf (by decide : 3 ≤ 5) a ≠ tailOf (by decide : 3 ≤ 5) b :=
    fun he => hab (prefix5_tail_ext a b hp he)
  have h := fivePrefix_of_prefix5 x y u v hp
  change χ (E.point (fivePrefix x y u v a) _)
      (E.point (fivePrefix x y u v b) _) = baseColor g (tailDelta a b)
  rw [← h]
  exact hi (a 3) (a 4) _ _ ht

end GrahamR
