import Graham.GridLocal
import Graham.CellAssembly
import Graham.GeometricProfiles

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Graham

/-- A horizontal two-layer sample inside the physical prefix grid. -/
def gridHorizontal {l b : ℕ} (co : WordCoordinates (l+b))
    (s : ChoiceWords (l+b)) (z : TailPick)
    (χ : Vertex (after (l+b) 3) → Vertex (after (l+b) 3) → Bool)
    (x y : Vertex l) (u : Vertex b) : Profile :=
  extractedProfile χ (twoLayer co s z (Fin.append x u) (Fin.append y u))

/-- A slice two-layer sample at a fixed horizontal position. -/
def gridSlice {l b : ℕ} (co : WordCoordinates (l+b))
    (s : ChoiceWords (l+b)) (z : TailPick)
    (χ : Vertex (after (l+b) 3) → Vertex (after (l+b) 3) → Bool)
    (x : Vertex l) (u v : Vertex b) : Profile :=
  extractedProfile χ (twoLayer co s z (Fin.append x u) (Fin.append x v))

theorem fivePoint_horizontal {l b : ℕ} (co : WordCoordinates (l+b))
    (s : ChoiceWords (l+b)) (z : TailPick) (x y : Vertex l) (u v : Vertex b)
    (a : Tail) (h k : Bool) :
    fivePoint co s z x y u v (layerVertex5 a h k) =
      twoLayer co s z (Fin.append x (if k then v else u))
        (Fin.append y (if k then v else u)) (layerVertex a h) := by
  have h3 : layerVertex5 a h k 3 = h := by cases h <;> cases k <;> rfl
  have h4 : layerVertex5 a h k 4 = k := by cases h <;> cases k <;> rfl
  have ht : tailOf (by decide : 3 ≤ 5) (layerVertex5 a h k) = a := by
    funext i
    fin_cases i <;> rfl
  change co.assemble (tailPoint s z
    (Fin.append (if layerVertex5 a h k 3 then y else x)
      (if layerVertex5 a h k 4 then v else u))
    (tailOf (by decide : 3 ≤ 5) (layerVertex5 a h k))) =
    co.assemble (tailPoint s z
      (if h then Fin.append y (if k then v else u) else
        Fin.append x (if k then v else u))
      (tailOf (by decide : 3 ≤ 4) (layerVertex a h)))
  rw [h3, h4, ht, layerVertex_tail]
  cases h <;> cases k <;> rfl

theorem gridHorizontal_eq {l b : ℕ} (co : WordCoordinates (l+b))
    (s : ChoiceWords (l+b)) (z : TailPick) (x y : Vertex l) (u v : Vertex b)
    (χ : Vertex (after (l+b) 3) → Vertex (after (l+b) 3) → Bool) (k : Bool) :
    sliceProfile (fiveColour co s z x y u v χ) k =
      gridHorizontal co s z χ x y (if k then v else u) := by
  funext i
  exact congrArg₂ χ (fivePoint_horizontal co s z x y u v _ false k)
    (fivePoint_horizontal co s z x y u v _ true k)

/-- Assemble a slice system from physical grid samples. The hypotheses
    state exactly which local certificates still have to be derived from
    stability and the selected policy. -/
def physicalSliceSystem {l b t : ℕ} {X : Type}
    (co : WordCoordinates (l+b)) (s : ChoiceWords (l+b)) (z : TailPick)
    (hs : ∀ i, Function.Injective (s i)) (hz : ∀ i, Function.Injective (z i))
    (χ : Vertex (after (l+b) 3) → Vertex (after (l+b) 3) → Bool)
    (hc : SymColor χ) (hn : ¬ HasMonoRect χ)
    (a : RawBase) (pos : X → Vertex l) (lev : Fin t → Vertex b)
    (hp : Function.Injective pos) (hl : Function.Injective lev)
    (hh : ∀ x y, x ≠ y → ∀ i,
      GoodProfile (rawId a) (gridHorizontal co s z χ (pos x) (pos y) (lev i)))
    (hv : ∀ x (ij : PairIndex t),
      GoodProfile (rawId a) (gridSlice co s z χ (pos x) (lev ij.val.1) (lev ij.val.2)))
    (hk : ∀ x y, x ≠ y → ∀ ij : PairIndex t,
      trims (gridSlice co s z χ (pos x) (lev ij.val.1) (lev ij.val.2)) a.mask =
        trims (gridSlice co s z χ (pos y) (lev ij.val.1) (lev ij.val.2)) a.mask →
      ∀ d e f g, key5 a.mask d e = key5 a.mask f g →
        fiveColour co s z (pos x) (pos y) (lev ij.val.1) (lev ij.val.2) χ d e =
          fiveColour co s z (pos x) (pos y) (lev ij.val.1) (lev ij.val.2) χ f g)
    (hb : ∀ x y, x ≠ y → ∀ ij : PairIndex t,
      trims (gridSlice co s z χ (pos x) (lev ij.val.1) (lev ij.val.2)) a.mask =
        trims (gridSlice co s z χ (pos y) (lev ij.val.1) (lev ij.val.2)) a.mask →
      ∀ i : Fin 13, ∀ d e, key5 a.mask d e = .internal (baseDirs.getD i.val 0) →
        fiveColour co s z (pos x) (pos y) (lev ij.val.1) (lev ij.val.2) χ d e =
          baseBit (rawId a) i.val) : SliceSystem a t X where
  horizontal x y i := gridHorizontal co s z χ (pos x) (pos y) (lev i)
  slice x ij := gridSlice co s z χ (pos x) (lev ij.val.1) (lev ij.val.2)
  slice_good := hv
  horizontal_good := hh
  local_cube := by
    intro x y hxy ij he
    have hlev : lev ij.val.1 ≠ lev ij.val.2 :=
      fun h => (ne_of_lt ij.property) (hl h)
    obtain ⟨f,hf,hp'⟩ := fivePoint_local co s z hs hz (hp.ne hxy) hlev χ hc hn
      (rawId a) a.mask (hk x y hxy ij he) (hb x y hxy ij he)
    refine ⟨f,hf,?_,?_⟩
    · simpa only [gridHorizontal_eq, Bool.false_eq_true, ↓reduceIte] using hp' false
    · simpa only [gridHorizontal_eq, ↓reduceIte] using hp' true

end Graham
