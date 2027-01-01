import GrahamR.FullPhysicalExtraction
import GrahamR.PhysicalFamily
import GrahamR.LayerTables

namespace Graham
namespace ProfileBracket

def rebase {g : ℕ} {x y : Profile} (h : x = y) (b : ProfileBracket g x) :
    ProfileBracket g y := h ▸ b

theorem code_rebase {g m : ℕ} {x y : Profile} (h : x = y) (b : ProfileBracket g x) :
    (b.rebase h).code m = b.code m := by
  cases h
  rfl

theorem select_rebase {g : ℕ} {x y : Profile} (h : x = y) (b : ProfileBracket g x)
    (e : Bool) : (b.rebase h).select e = b.select e := by
  cases h
  rfl

end ProfileBracket
end Graham

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Equal bracket codes for the two physical vertical profiles allow a
    masked witness to be assembled without changing its horizontal profiles. -/
theorem pairCompatible_of_physical_brackets {l b n : ℕ}
    (E : TailEmbedding (l+b) n) {x y : Vertex l} {u v : Vertex b}
    (hxy : x ≠ y) (huv : u ≠ v) (χ : Vertex n → Vertex n → Bool)
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (hst : E.Stable χ)
    (B : BaseData) (e : Bool)
    (hi : ∀ (r s : Bool) (a b : Tail), a ≠ b →
      χ (E.point (joinWords (if r then y else x) (if s then v else u)) a)
        (E.point (joinWords (if r then y else x) (if s then v else u)) b) =
        baseColor B.g (diff a b))
    (hflat : ∀ (s : Bool), extractedProfile χ
      (E.layer (joinWords x (if s then v else u)) (joinWords y (if s then v else u))) 26 = e)
    (br : (r : Bool) → ProfileBracket B.g
      (extractedProfile χ (E.layer (joinWords (if r then y else x) u)
        (joinWords (if r then y else x) v))))
    (hb : (br false).code B.compareMask = (br true).code B.compareMask)
    (hm : B.compareMask < 2^27) :
    PairCompatible B
      (extractedProfile χ (E.layer (joinWords x u) (joinWords y u)))
      (extractedProfile χ (E.layer (joinWords x v) (joinWords y v))) := by
  obtain ⟨f,hf,hh,hv⟩ := fivePoint_full_of_corners E hxy huv χ hc hn hst B.g hi
  let b' (r : Bool) : ProfileBracket B.g (sliceFromKeys f r) :=
    (br r).rebase (hv r).symm
  have hb' : (b' false).code B.compareMask = (b' true).code B.compareMask := by
    simpa only [b', ProfileBracket.code_rebase] using hb
  have hflat' : ∀ s, horizontalProfile f s 26 = e := by
    intro s
    rw [hh s]
    exact hflat s
  obtain ⟨f',hf',hh',_⟩ := masked_of_unmasked_brackets hf hflat' b' hb'
    (mask_index_valid hm)
  exact ⟨f',hf', (hh' false).trans (hh false), (hh' true).trans (hh true)⟩

/-- Equal bracket codes for the two physical vertical profiles allow a
    masked witness to be assembled without changing its horizontal profiles. -/
theorem pairCompatible_of_physical_selections {l b n : ℕ}
    (E : TailEmbedding (l+b) n) {x y : Vertex l} {u v : Vertex b}
    (hxy : x ≠ y) (huv : u ≠ v) (χ : Vertex n → Vertex n → Bool)
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ) (hst : E.Stable χ)
    (B : BaseData) (e : Bool)
    (hi : ∀ (r s : Bool) (a b : Tail), a ≠ b →
      χ (E.point (joinWords (if r then y else x) (if s then v else u)) a)
        (E.point (joinWords (if r then y else x) (if s then v else u)) b) =
        baseColor B.g (diff a b))
    (hflat : ∀ (s : Bool), extractedProfile χ
      (E.layer (joinWords x (if s then v else u)) (joinWords y (if s then v else u))) 26 = e)
    (br : (r : Bool) → ProfileBracket B.g
      (extractedProfile χ (E.layer (joinWords (if r then y else x) u)
        (joinWords (if r then y else x) v))))
    (hb : ∀ i : Fin 27, B.compareMask.testBit i.val = true →
      (br false).select e i = (br true).select e i)
    (hm : B.compareMask < 2^27) :
    PairCompatible B
      (extractedProfile χ (E.layer (joinWords x u) (joinWords y u)))
      (extractedProfile χ (E.layer (joinWords x v) (joinWords y v))) := by
  obtain ⟨f,hf,hh,hv⟩ := fivePoint_full_of_corners E hxy huv χ hc hn hst B.g hi
  let b' (r : Bool) : ProfileBracket B.g (sliceFromKeys f r) :=
    (br r).rebase (hv r).symm
  have hb' : ∀ i : Fin 27, B.compareMask.testBit i.val = true →
      (b' false).select e i = (b' true).select e i := by
    intro i hi
    simpa only [b', ProfileBracket.select_rebase] using hb i hi
  have hflat' : ∀ s, horizontalProfile f s 26 = e := by
    intro s
    rw [hh s]
    exact hflat s
  obtain ⟨f',hf',hh',_⟩ := masked_of_unmasked_selections hf hflat' b' hb'
    (mask_index_valid hm)
  exact ⟨f',hf', (hh' false).trans (hh false), (hh' true).trans (hh true)⟩

/-- A row/column family with equal projected bracket codes yields
    compatible profile pairs within each central-colour class. -/
theorem physical_pairs_of_brackets {l b n t : ℕ}
    (E : TailEmbedding (l+b) n) {x y : Vertex l} (hxy : x ≠ y)
    (u : Fin t → Vertex b) (hu : Function.Injective u)
    (χ : Vertex n → Vertex n → Bool) (hc : SymColor χ)
    (hn : ¬ HasMonoRect χ) (hst : E.Stable χ) (B : BaseData)
    (hi : ∀ i (r : Bool) (a c : Tail), a ≠ c →
      χ (E.point (joinWords (if r then y else x) (u i)) a)
        (E.point (joinWords (if r then y else x) (u i)) c) =
        baseColor B.g (diff a c))
    (br : (r : Bool) → (i j : Fin t) → i < j → ProfileBracket B.g
      (extractedProfile χ (E.layer (joinWords (if r then y else x) (u i))
        (joinWords (if r then y else x) (u j)))))
    (he : ∀ i j (hij : i < j), (br false i j hij).code B.compareMask =
      (br true i j hij).code B.compareMask)
    (hm : B.compareMask < 2^27) :
    let H := fun i => extractedProfile χ
      (E.layer (joinWords x (u i)) (joinWords y (u i)))
    (∀ i, GoodProfile B.g (H i)) ∧
    (∀ i j, i < j → H i 26 = H j 26 → PairCompatible B (H i) (H j)) := by
  dsimp only
  constructor
  · intro i
    have hne : joinWords x (u i) ≠ joinWords y (u i) :=
      fun h => hxy (joinWords_inj h).1
    apply E.layer_good_of_tables χ hc hn hst hne
    · exact hi i false
    · exact hi i true
  · intro i j hij hcent
    have hf : ∀ (s : Bool), extractedProfile χ
        (E.layer (joinWords x (if s then u j else u i))
          (joinWords y (if s then u j else u i))) 26 =
        extractedProfile χ (E.layer (joinWords x (u i)) (joinWords y (u i))) 26 := by
      intro s
      cases s
      · rfl
      · exact hcent.symm
    exact pairCompatible_of_physical_brackets E hxy (hu.ne (ne_of_lt hij))
      χ hc hn hst B _
      (fun r s a c hac => by
        cases s
        · exact hi i r a c hac
        · exact hi j r a c hac)
      hf (fun r => br r i j hij) (he i j hij) hm

/-- Only the chosen colour class requires a common masked witness. -/
theorem physical_colour_pairs_of_selections {l b n t : ℕ}
    (E : TailEmbedding (l+b) n) {x y : Vertex l} (hxy : x ≠ y)
    (u : Fin t → Vertex b) (hu : Function.Injective u)
    (χ : Vertex n → Vertex n → Bool) (hc : SymColor χ)
    (hn : ¬ HasMonoRect χ) (hst : E.Stable χ) (B : BaseData) (e : Bool)
    (hi : ∀ i (r : Bool) (a c : Tail), a ≠ c →
      χ (E.point (joinWords (if r then y else x) (u i)) a)
        (E.point (joinWords (if r then y else x) (u i)) c) =
        baseColor B.g (diff a c))
    (br : (r : Bool) → (i j : Fin t) → i < j → ProfileBracket B.g
      (extractedProfile χ (E.layer (joinWords (if r then y else x) (u i))
        (joinWords (if r then y else x) (u j)))))
    (he : ∀ i j (hij : i < j), ∀ k : Fin 27, B.compareMask.testBit k.val = true →
      (br false i j hij).select e k = (br true i j hij).select e k)
    (hm : B.compareMask < 2^27) :
    let H := fun i => extractedProfile χ
      (E.layer (joinWords x (u i)) (joinWords y (u i)))
    (∀ i, GoodProfile B.g (H i)) ∧
    (∀ i j, i < j → H i 26 = e → H j 26 = e → PairCompatible B (H i) (H j)) := by
  dsimp only
  constructor
  · intro i
    have hne : joinWords x (u i) ≠ joinWords y (u i) :=
      fun h => hxy (joinWords_inj h).1
    apply E.layer_good_of_tables χ hc hn hst hne
    · exact hi i false
    · exact hi i true
  · intro i j hij hci hcj
    have hf : ∀ (s : Bool), extractedProfile χ
        (E.layer (joinWords x (if s then u j else u i))
          (joinWords y (if s then u j else u i))) 26 = e := by
      intro s
      cases s
      · exact hci
      · exact hcj
    exact pairCompatible_of_physical_selections E hxy (hu.ne (ne_of_lt hij))
      χ hc hn hst B e
      (fun r s a c hac => by
        cases s
        · exact hi i r a c hac
        · exact hi j r a c hac)
      hf (fun r => br r i j hij) (he i j hij) hm

end GrahamR
