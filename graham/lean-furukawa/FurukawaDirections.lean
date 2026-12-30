import Graham.FurukawaDirection

namespace GrahamFurukawa
open Graham

abbrev Vector := Fin 6 → ℤ
abbrev VectorColor := Vector → Bool

def EvenColor (c : VectorColor) : Prop := ∀ v, c (-v) = c v

def vectorColor (c : VectorColor) (x y : Word 6) : Bool :=
  c (direction x y)

theorem vectorColor_sym {c : VectorColor} (hc : EvenColor c) :
    SymColor (vectorColor c) := by
  intro x y
  change c (direction x y) = c (direction y x)
  rw [direction_swap x y, hc]

theorem vectorColor_same {c : VectorColor} (hc : EvenColor c)
    (x y u v : Word 6) (h : SameDirection x y u v) :
    vectorColor c x y = vectorColor c u v := by
  rcases h with h|h
  · exact congrArg c h
  · exact (congrArg c h).trans (hc _)

noncomputable def extendColor (χ : Word 6 → Word 6 → Bool) (v : Vector) : Bool :=
  @decide (∃ x y, direction x y = v ∧ χ x y = true) (Classical.propDecidable _)

theorem extendColor_direction {χ : Word 6 → Word 6 → Bool}
    (hp : ∀ x y u v, SameDirection x y u v → χ x y = χ u v)
    (x y : Word 6) : extendColor χ (direction x y) = χ x y := by
  classical
  cases h : χ x y
  · have hn : ¬ ∃ u v, direction u v = direction x y ∧ χ u v = true := by
      rintro ⟨u,v,hu,hv⟩
      have he := hp u v x y (Or.inl hu)
      rw [h, hv] at he
      cases he
    simp [extendColor, hn]
  · have he : ∃ u v, direction u v = direction x y ∧ χ u v = true :=
      ⟨x,y,rfl,h⟩
    simp [extendColor, he]

theorem extendColor_even {χ : Word 6 → Word 6 → Bool} (hs : SymColor χ) :
    EvenColor (extendColor χ) := by
  classical
  intro v
  have he : (∃ x y, direction x y = -v ∧ χ x y = true) ↔
      (∃ x y, direction x y = v ∧ χ x y = true) := by
    constructor
    · rintro ⟨x,y,hd,hc⟩
      refine ⟨y,x,?_, (hs y x).trans hc⟩
      rw [direction_swap x y, hd, neg_neg]
    · rintro ⟨x,y,hd,hc⟩
      refine ⟨y,x,?_, (hs y x).trans hc⟩
      rw [direction_swap x y, hd]
  apply Bool.eq_iff_iff.mpr
  simpa only [extendColor, decide_eq_true_eq] using he

/-- Every even colouring of signed directions has a monochromatic rectangle. -/
def VectorSeed : Prop :=
  ∀ c : VectorColor, EvenColor c → HasMonoRect (vectorColor c)

theorem directionSeed_iff_vectorSeed : DirectionSeed ↔ VectorSeed := by
  constructor
  · intro hs c hc
    exact hs (vectorColor c) (vectorColor_sym hc) (vectorColor_same hc)
  · intro hs χ hc hp
    have he : vectorColor (extendColor χ) = χ := by
      funext x y
      exact extendColor_direction hp x y
    have hm := hs (extendColor χ) (extendColor_even hc)
    rwa [he] at hm

theorem parallelSeed_iff_vectorSeed : ParallelSeed ↔ VectorSeed :=
  parallelSeed_iff_directionSeed.trans directionSeed_iff_vectorSeed

end GrahamFurukawa

#print axioms GrahamFurukawa.parallelSeed_iff_vectorSeed
