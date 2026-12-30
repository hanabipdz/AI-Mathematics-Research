import Graham.FurukawaLift
import Graham.Basic

namespace GrahamFurukawa
open Graham

noncomputable def wordCode : Word 6 ≃ Fin 64 :=
  Fintype.equivOfCardEq (by simp [Word])

noncomputable def pattern (χ : Word 6 → Word 6 → Bool) : PairIndex 64 → Bool :=
  fun p => χ (wordCode.symm p.1.1) (wordCode.symm p.1.2)

def offDiag (χ : Word 6 → Word 6 → Bool) (x y : Word 6) : Bool :=
  if x = y then false else χ x y

theorem offDiag_sym {χ : Word 6 → Word 6 → Bool} (h : SymColor χ) :
    SymColor (offDiag χ) := by
  classical
  intro x y
  by_cases e : x = y
  · subst y; rfl
  · simp [offDiag, e, Ne.symm e, h x y]

theorem pattern_ext {χ ψ : Word 6 → Word 6 → Bool}
    (hc : SymColor χ) (hd : SymColor ψ)
    (h : pattern χ = pattern ψ) (x y : Word 6) :
    offDiag χ x y = offDiag ψ x y := by
  classical
  by_cases e : x = y
  · simp [offDiag, e]
  · have en : wordCode x ≠ wordCode y := fun he => e (wordCode.injective he)
    rcases lt_or_gt_of_ne en with hl | hl
    · have he := congrFun h (⟨(wordCode x, wordCode y), hl⟩ : PairIndex 64)
      simpa [pattern, offDiag, e] using he
    · have he := congrFun h (⟨(wordCode y, wordCode x), hl⟩ : PairIndex 64)
      have he' : χ y x = ψ y x := by simpa [pattern] using he
      simpa [offDiag, e, hc x y, hd x y] using he'

/-- The Ramsey premise uses exactly the 2016 unordered pairs of 64 vertices. -/
def Ramsey12Edges (n : ℕ) : Prop :=
  ∀ c : (Fin 12 → Fin n) → (PairIndex 64 → Bool),
    ∃ t : Fin 13 → Fin n, Function.Injective t ∧
      ∀ a b, c (t ∘ skip a) = c (t ∘ skip b)

theorem pairIndex_64_card : Fintype.card (PairIndex 64) = 2016 := by
  rw [pairIndex_card]
  decide

theorem nstar_le_of_ramsey {n : ℕ} (seed : ParallelSeed) (hr : Ramsey12 n) :
    Nstar ≤ n := Nat.sInf_le (show n ∈ {m : ℕ | Forces m} from forces_of_ramsey seed hr)

theorem nstar_lt_of_ramsey {n m : ℕ} (seed : ParallelSeed) (hr : Ramsey12 n)
    (hn : n < m) : Nstar < m := lt_of_le_of_lt (nstar_le_of_ramsey seed hr) hn

theorem place12_skip {n : ℕ} (t : Fin 13 → Fin n) (a : Fin 13) :
    place12 (t ∘ skip a) = placed t a := rfl

noncomputable def clean {V : Type*} (χ : V → V → Bool) (x y : V) : Bool :=
  @ite Bool (x = y) (Classical.propDecidable _) false (χ x y)

theorem forces_of_ramseyEdges {n : ℕ} (seed : ParallelSeed) (hr : Ramsey12Edges n) :
    Forces n := by
  classical
  intro χ hs
  obtain ⟨t,ht,hh⟩ := hr
    (fun u => pattern (fun x y => χ (place12 u x) (place12 u y)))
  have hc (a b : Fin 13) (x y : Word 6) :
      clean χ (placed t a x) (placed t a y) =
        clean χ (placed t b x) (placed t b y) := by
    have he := pattern_ext
      (χ := fun x y => χ (place12 (t ∘ skip a) x) (place12 (t ∘ skip a) y))
      (ψ := fun x y => χ (place12 (t ∘ skip b) x) (place12 (t ∘ skip b) y))
      (fun x y => hs _ _) (fun x y => hs _ _) (hh a b) x y
    simp only [place12_skip] at he
    by_cases h : x = y
    · subst y; simp [clean]
    · simpa [offDiag, clean, h, (placed_injective t ht a).ne h,
        (placed_injective t ht b).ne h] using he
  let χ' := clean χ
  have hs' : SymColor χ' := by
    intro x y
    by_cases h : x = y
    · subst y; rfl
    · simpa [χ', clean, h, Ne.symm h] using hs x y
  let ψ := fun x y => χ' (placed t 12 x) (placed t 12 y)
  have hp : SymColor ψ := fun x y => hs' _ _
  have hm : HasMonoRect ψ := seed ψ hp
    (fun x y x' y' hd he => parallel_colour (placed t) χ'
      (fun j x hx => placed_shift t j x hx) hc x y x' y' hd he)
  obtain ⟨a,b,c,d,hrect,hmono⟩ := lift_mono t ht 12 χ' hm
  have hm' : Mono χ a b c d := by
    simpa [Mono, χ', clean, hrect.1, hrect.2.1, hrect.2.2.1,
      hrect.2.2.2.1, hrect.2.2.2.2.1, hrect.2.2.2.2.2.1] using hmono
  exact (monoPlane_iff_monoRect hs).2 ⟨a,b,c,d,hrect,hm'⟩

theorem nstar_le_of_ramseyEdges {n : ℕ} (seed : ParallelSeed)
    (hr : Ramsey12Edges n) : Nstar ≤ n :=
  Nat.sInf_le (show n ∈ {m : ℕ | Forces m} from forces_of_ramseyEdges seed hr)

end GrahamFurukawa

#print axioms GrahamFurukawa.pattern_ext
#print axioms GrahamFurukawa.pairIndex_64_card
#print axioms GrahamFurukawa.nstar_lt_of_ramsey

#print axioms GrahamFurukawa.forces_of_ramseyEdges
#print axioms GrahamFurukawa.nstar_le_of_ramseyEdges
