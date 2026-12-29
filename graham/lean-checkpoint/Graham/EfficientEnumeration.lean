import Graham.MaskEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Graham

theorem ruleCheck_eq_sourcesValid (g : ℕ) (x : Profile) :
    ruleCheck g x = sourcesValid x (rules4 g) := by
  apply Bool.eq_iff_iff.mpr
  exact (ruleCheck_iff _ _).trans (goodProfile_sourcesValid _ _).symm

def efficientEnum (rs : List (List ColorSource)) (cs : List (ℕ × Bool)) :
    List (Fin 27) → ℕ → ℕ → List ℕ
  | [], yes, no =>
      if maskBlocked cs yes no then []
      else if sourcesValid (enumProfile yes) rs then [yes] else []
  | i :: rest, yes, no =>
      if maskBlocked cs yes no then []
      else efficientEnum rs cs rest yes (no ||| 2^i.val) ++
        efficientEnum rs cs rest (yes ||| 2^i.val) no

theorem efficientEnum_eq (g : ℕ) (is : List (Fin 27)) (yes no : ℕ) :
    efficientEnum (rules4 g) (compileMasks (rules4 g)) is yes no =
      maskEnumerate g (compileMasks (rules4 g)) is yes no := by
  induction is generalizing yes no with
  | nil => simp only [efficientEnum, maskEnumerate, ← ruleCheck_eq_sourcesValid]
  | cons i is ih => simp only [efficientEnum, maskEnumerate, ih]

def efficientProfiles (g : ℕ) : List ℕ :=
  let rs := rules4 g
  efficientEnum rs (compileMasks rs) (List.finRange 27) 0 0

theorem efficientProfiles_eq (g : ℕ) : efficientProfiles g = maskProfiles g :=
  efficientEnum_eq _ _ _ _

theorem good_in_efficientProfiles {g : ℕ} {x : Profile} (hx : GoodProfile g x) :
    ∃ n ∈ efficientProfiles g, enumProfile n = x := by
  rw [efficientProfiles_eq]
  exact good_in_maskProfiles hx

theorem efficientEnum_sound (g : ℕ) (is : List (Fin 27)) (yes no n : ℕ)
    (hn : n ∈ efficientEnum (rules4 g) (compileMasks (rules4 g)) is yes no) :
    GoodProfile g (enumProfile n) := by
  induction is generalizing yes no with
  | nil =>
    simp only [efficientEnum] at hn
    split at hn
    · simp at hn
    · split at hn
      next hv =>
        have he : n = yes := by simpa using hn
        subst n
        exact (goodProfile_sourcesValid _ _).mp hv
      next => simp at hn
  | cons i is ih =>
    simp only [efficientEnum] at hn
    split at hn
    · simp at hn
    · rcases List.mem_append.mp hn with h|h
      · exact ih _ _ h
      · exact ih _ _ h

theorem mem_efficientProfiles {g n : ℕ} (h : n ∈ efficientProfiles g) :
    GoodProfile g (enumProfile n) :=
  efficientEnum_sound g _ _ _ n h

end Graham
