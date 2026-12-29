import Graham.RulesComplete

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Graham

/-- An executable test using the complete four-cube rectangle list. -/
def ruleCheck (g : ℕ) (x : Profile) : Bool :=
  rects4.all fun q => decide (¬ Mono (color4 g x) (vertexNat4 q.1)
    (vertexNat4 q.2.1) (vertexNat4 q.2.2.1) (vertexNat4 q.2.2.2))

theorem ruleCheck_iff (g : ℕ) (x : Profile) :
    ruleCheck g x = true ↔ GoodProfile g x := by
  simp only [ruleCheck, List.all_eq_true, decide_eq_true_eq]
  exact (goodProfile_iff_rules g x).symm

/-- Enumerate extensions, pruning whenever a monochromatic rectangle is forced. -/
def enumerateFrom (g : ℕ) (s : PartialProfile) : List (Fin 27) → List Profile
  | [] => if ruleCheck g (fillProfile s) then [fillProfile s] else []
  | i :: rest =>
      if blocked (rules4 g) s then []
      else enumerateFrom g (Function.update s i (some false)) rest ++
        enumerateFrom g (Function.update s i (some true)) rest

theorem enumerateFrom_sound (g : ℕ) (s : PartialProfile) (is : List (Fin 27))
    (x : Profile) (h : x ∈ enumerateFrom g s is) : GoodProfile g x := by
  induction is generalizing s with
  | nil =>
    simp only [enumerateFrom] at h
    split at h
    next hh =>
      have he : x = fillProfile s := by simpa using h
      subst x
      exact (ruleCheck_iff _ _).mp hh
    next => simp at h
  | cons i rest ih =>
    simp only [enumerateFrom] at h
    split at h
    next => simp at h
    next =>
      rcases List.mem_append.mp h with h|h
      · exact ih _ h
      · exact ih _ h

theorem enumerateFrom_complete {g : ℕ} {x : Profile} (hx : GoodProfile g x)
    (is : List (Fin 27)) (s : PartialProfile) (he : Extends x s)
    (ha : ∀ i, i ∉ is → s i = some (x i)) :
    x ∈ enumerateFrom g s is := by
  induction is generalizing s with
  | nil =>
    have hh : fillProfile s = x := by
      funext i
      simp [fillProfile, ha i (by simp)]
    simp [enumerateFrom, hh, (ruleCheck_iff g x).mpr hx]
  | cons i rest ih =>
    have hb := blocked_sound hx he
    have ha' (b : Bool) : ∀ j, j ∉ rest → j ≠ i →
        Function.update s i (some b) j = some (x j) := by
      intro j hj hji
      rw [Function.update_of_ne hji]
      exact ha j (by simp [hj, hji])
    have hi : ∀ j, j ∉ rest → Function.update s i (some (x i)) j = some (x j) := by
      intro j hj
      by_cases hji : j = i
      · subst j; simp
      · exact ha' _ j hj hji
    have hh := ih _ (extends_update he i) hi
    simp only [enumerateFrom, hb, Bool.false_eq_true, ↓reduceIte, List.mem_append]
    cases hc : x i with
    | false => exact Or.inl (by simpa [hc] using hh)
    | true => exact Or.inr (by simpa [hc] using hh)

def enumerateProfiles (g : ℕ) : List Profile :=
  enumerateFrom g emptyProfile (List.finRange 27)

theorem mem_enumerateProfiles (g : ℕ) (x : Profile) :
    x ∈ enumerateProfiles g ↔ GoodProfile g x := by
  constructor
  · exact enumerateFrom_sound g _ _ x
  · intro hx
    exact enumerateFrom_complete hx _ _ (empty_extends x)
      (fun i hi => (hi (List.mem_finRange i)).elim)

end Graham
