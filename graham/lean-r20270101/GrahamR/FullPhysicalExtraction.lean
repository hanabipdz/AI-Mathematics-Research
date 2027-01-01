import GrahamR.PhysicalCompatibility
import Graham.FullExtraction

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem verticalProfile_fiveColour {l b n : ℕ} (E : TailEmbedding (l+b) n)
    (x y : Vertex l) (u v : Vertex b) (χ : Vertex n → Vertex n → Bool) (s : Bool) :
    verticalProfile (fiveColour E x y u v χ) s =
      extractedProfile χ (E.layer (joinWords (if s then y else x) u)
        (joinWords (if s then y else x) v)) := by
  funext i
  change χ (fivePoint E x y u v (layerVertex5 (minusTail (tailDirs.getD i.val 0)) s false))
      (fivePoint E x y u v (layerVertex5 (plusTail (tailDirs.getD i.val 0)) s true)) = _
  have h (w : Tail) (t : Bool) :
      fivePoint E x y u v (layerVertex5 w s t) =
        E.layer (joinWords (if s then y else x) u)
          (joinWords (if s then y else x) v) (layerVertex w t) := by
    have ht : tailOf (by decide : 3 ≤ 5) (layerVertex5 w s t) = w := by
      funext i
      fin_cases i <;> rfl
    rw [TailEmbedding.layer_vertex]
    change E.point (fivePrefix x y u v (layerVertex5 w s t))
        (tailOf (by decide : 3 ≤ 5) (layerVertex5 w s t)) =
      E.point (if t then joinWords (if s then y else x) v
        else joinWords (if s then y else x) u) w
    rw [ht]
    cases s <;> cases t <;> rfl
  rw [h, h]
  rfl

/-- A physical five-cube gives an unmasked local certificate with all
    horizontal and vertical profiles preserved. -/
theorem fivePoint_full_of_corners {l b n : ℕ} (E : TailEmbedding (l+b) n)
    {x y : Vertex l} {u v : Vertex b} (hxy : x ≠ y) (huv : u ≠ v)
    (χ : Vertex n → Vertex n → Bool) (hc : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hst : E.Stable χ) (g : ℕ)
    (hi : ∀ (r s : Bool) (a b : Tail), a ≠ b →
      χ (E.point (joinWords (if r then y else x) (if s then v else u)) a)
        (E.point (joinWords (if r then y else x) (if s then v else u)) b) =
        baseColor g (diff a b)) :
    ∃ f : EdgeKey → Bool, Local5 g 0 f ∧
      (∀ s, horizontalProfile f s = extractedProfile χ
        (E.layer (joinWords x (if s then v else u)) (joinWords y (if s then v else u)))) ∧
      (∀ r, sliceFromKeys f r = extractedProfile χ
        (E.layer (joinWords (if r then y else x) u) (joinWords (if r then y else x) v))) := by
  have hs' : SymColor (fiveColour E x y u v χ) := fun a b => hc _ _
  have hn' : ¬ HasMonoRect (fiveColour E x y u v χ) := by
    rintro ⟨a,b,c,d,hr,hm⟩
    exact hn ⟨_,_,_,_,fivePoint_rect E hxy huv hr,hm⟩
  have hi' : ∀ a b, a ≠ b → prefix5 a = prefix5 b →
      fiveColour E x y u v χ a b = baseColor g (tailDelta a b) := by
    intro a b hab hp
    have ht : tailOf (by decide : 3 ≤ 5) a ≠ tailOf (by decide : 3 ≤ 5) b :=
      fun he => hab (prefix5_tail_ext a b hp he)
    have h := fivePrefix_of_prefix5 x y u v hp
    change χ (E.point (fivePrefix x y u v a) _) (E.point (fivePrefix x y u v b) _) = _
    rw [← h]
    exact hi (a 3) (a 4) _ _ ht
  obtain ⟨f,hf,_,hh,hv⟩ := local5_full_of_internal_uniform g _ hs' hn' hi'
    (fiveColour_stable E x y u v χ hst)
  exact ⟨f,hf, fun s => (hh s).trans (sliceProfile_fiveColour E x y u v χ s),
    fun s => (hv s).trans (verticalProfile_fiveColour E x y u v χ s)⟩

end GrahamR
