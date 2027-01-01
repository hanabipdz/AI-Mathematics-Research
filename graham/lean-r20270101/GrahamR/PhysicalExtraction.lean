import GrahamR.FiveLocal
import Graham.EdgeExtraction

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem prefix5_bits : ∀ a b : Vertex 5, prefix5 a = prefix5 b →
    a 3 = b 3 ∧ a 4 = b 4 := by
  decide

theorem prefix5_tail_ext : ∀ a b : Vertex 5, prefix5 a = prefix5 b →
    tailOf (by decide : 3 ≤ 5) a = tailOf (by decide : 3 ≤ 5) b → a = b := by
  decide

theorem fivePrefix_of_prefix5 {l b : ℕ} (x y : Vertex l) (u v : Vertex b)
    {a c : Vertex 5} (h : prefix5 a = prefix5 c) :
    fivePrefix x y u v a = fivePrefix x y u v c := by
  obtain ⟨h₃,h₄⟩ := prefix5_bits a c h
  simp only [fivePrefix, h₃, h₄]

/-- Stability of the selected tail embedding implies stability for any fixed
    pair of prefix corners of a five-cube. -/
theorem fiveColour_stable {l b n : ℕ} (E : TailEmbedding (l+b) n)
    (x y : Vertex l) (u v : Vertex b) (χ : Vertex n → Vertex n → Bool)
    (hst : E.Stable χ) :
    ∀ a b c d, prefix5 a ≠ prefix5 b → prefix5 a = prefix5 c →
      prefix5 b = prefix5 d → tailDelta a b = tailDelta c d →
      fiveColour E x y u v χ a b = fiveColour E x y u v χ c d := by
  intro a b c d _ hac hbd hd
  have ha := fivePrefix_of_prefix5 x y u v hac
  have hb := fivePrefix_of_prefix5 x y u v hbd
  change χ (E.point (fivePrefix x y u v a) _)
      (E.point (fivePrefix x y u v b) _) =
    χ (E.point (fivePrefix x y u v c) _) (E.point (fivePrefix x y u v d) _)
  rw [ha, hb]
  exact hst _ _ _ _ _ _ hd

/-- It suffices to normalize the internal edges at the four prefix corners.
    The remaining key equalities follow from stability of the embedding. -/
theorem fivePoint_local_of_corners {l b n : ℕ} (E : TailEmbedding (l+b) n)
    {x y : Vertex l} {u v : Vertex b} (hxy : x ≠ y) (huv : u ≠ v)
    (χ : Vertex n → Vertex n → Bool) (hc : SymColor χ) (hn : ¬ HasMonoRect χ)
    (hst : E.Stable χ) (g : ℕ)
    (hi : ∀ (r s : Bool) (a b : Tail), a ≠ b →
      χ (E.point (joinWords (if r then y else x) (if s then v else u)) a)
        (E.point (joinWords (if r then y else x) (if s then v else u)) b) =
        baseColor g (diff a b)) :
    ∃ f : EdgeKey → Bool, Local5 g 0 f ∧
      ∀ s, horizontalProfile f s = sliceProfile (fiveColour E x y u v χ) s := by
  have hs' : SymColor (fiveColour E x y u v χ) := fun a b => hc _ _
  have hn' : ¬ HasMonoRect (fiveColour E x y u v χ) := by
    rintro ⟨a,b,c,d,hr,hm⟩
    exact hn ⟨_,_,_,_,fivePoint_rect E hxy huv hr,hm⟩
  apply local5_of_internal_uniform g _ hs' hn' _ (fiveColour_stable E x y u v χ hst)
  intro a b hab hp
  have ht : tailOf (by decide : 3 ≤ 5) a ≠ tailOf (by decide : 3 ≤ 5) b :=
    fun he => hab (prefix5_tail_ext a b hp he)
  have h := fivePrefix_of_prefix5 x y u v hp
  change χ (E.point (fivePrefix x y u v a) _)
      (E.point (fivePrefix x y u v b) _) = baseColor g (tailDelta a b)
  rw [← h]
  exact hi (a 3) (a 4) _ _ ht

end GrahamR
