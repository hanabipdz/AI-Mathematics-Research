import Graham.ProfileEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Graham

/-- The rule table is computed once and shared by all branches. -/
def enumerateWithRules (g : ℕ) (rs : List (List ColorSource)) :
    List (Fin 27) → PartialProfile → List Profile
  | [], s => if ruleCheck g (fillProfile s) then [fillProfile s] else []
  | i :: rest, s =>
      if blocked rs s then []
      else enumerateWithRules g rs rest (Function.update s i (some false)) ++
        enumerateWithRules g rs rest (Function.update s i (some true))

theorem enumerateWithRules_eq (g : ℕ) (is : List (Fin 27)) (s : PartialProfile) :
    enumerateWithRules g (rules4 g) is s = enumerateFrom g s is := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [enumerateWithRules, enumerateFrom, ih]

def fastProfiles (g : ℕ) : List Profile :=
  let rs := rules4 g
  enumerateWithRules g rs (List.finRange 27) emptyProfile

theorem fastProfiles_eq (g : ℕ) : fastProfiles g = enumerateProfiles g :=
  enumerateWithRules_eq g _ _

theorem mem_fastProfiles (g : ℕ) (x : Profile) :
    x ∈ fastProfiles g ↔ GoodProfile g x := by
  rw [fastProfiles_eq]
  exact mem_enumerateProfiles g x

end Graham
