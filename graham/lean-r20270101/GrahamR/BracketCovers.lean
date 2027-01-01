import GrahamR.RowSeparation

namespace Graham
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A finite certificate for the number of two-sided bracket codes.
    Its elements can be supplied by a checked enumeration. -/
structure BracketCover (g m : ℕ) where
  codes : Finset (Profile × Profile)
  covers : ∀ x, GoodProfile g x → ∃ b : ProfileBracket g x, b.code m ∈ codes

noncomputable def BracketCover.pick {g m : ℕ} (C : BracketCover g m)
    (x : Profile) (hx : GoodProfile g x) : ProfileBracket g x :=
  (C.covers x hx).choose

noncomputable def BracketCover.label {g m : ℕ} (C : BracketCover g m)
    (x : Profile) (hx : GoodProfile g x) : Fin C.codes.card :=
  C.codes.equivFin ⟨(C.pick x hx).code m, (C.covers x hx).choose_spec⟩

theorem BracketCover.label_sound {g m : ℕ} (C : BracketCover g m)
    {x y : Profile} (hx : GoodProfile g x) (hy : GoodProfile g y)
    (h : C.label x hx = C.label y hy) :
    (C.pick x hx).code m = (C.pick y hy).code m := by
  have hh := C.codes.equivFin.injective h
  exact congrArg Subtype.val hh

/-- Every feasible profile brackets itself. -/
def ProfileBracket.self {g : ℕ} (x : Profile) (hx : GoodProfile g x) :
    ProfileBracket g x :=
  ⟨x,x,hx,hx,fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl⟩

theorem restrictProfile_eq_of_project {x y : Profile} {m : ℕ}
    (h : project x m = project y m) : restrictProfile x m = restrictProfile y m := by
  funext i
  cases hi : m.testBit i.val
  · simp [restrictProfile, hi]
  · have he := @project_at x y m h i hi
    simp [restrictProfile, hi, he]

/-- The uncompressed projection is always a valid bracket cover. -/
noncomputable def directBracketCover (g m : ℕ) : BracketCover g m := by
  classical
  let C := (profiles g).image fun x => (restrictProfile x m, restrictProfile x m)
  refine ⟨C, ?_⟩
  intro x hx
  refine ⟨ProfileBracket.self x hx, ?_⟩
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩

theorem directBracketCover_card_le (g m : ℕ) :
    (directBracketCover g m).codes.card ≤ (projected g m).card := by
  classical
  let P := (profiles g).image fun x => project x m
  -- A natural projection determines its restricted profile.
  let F : ℕ → Profile := fun k i => k.testBit i.val
  have he (x : Profile) : F (project x m) = restrictProfile x m := by
    funext i
    exact project_testBit x m i
  have hh : (directBracketCover g m).codes = P.image (fun k => (F k, F k)) := by
    change (profiles g).image _ = ((profiles g).image _).image _
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x hx
    exact (congrArg (fun z => (z,z)) (he x)).symm
  rw [hh]
  exact Finset.card_image_le

/-- A joint cover stores only the lower projections. It may exploit a
    compatibility relation between the two original profiles. -/
structure JointBracketCover (g h m n : ℕ) (rel : Profile → Profile → Prop) where
  codes : Finset (Profile × Profile)
  covers : ∀ x y, GoodProfile g x → GoodProfile h y → rel x y →
    ∃ a : ProfileBracket g x, ∃ b : ProfileBracket h y,
      (restrictProfile a.low m, restrictProfile b.low n) ∈ codes

noncomputable def JointBracketCover.picks {g h m n : ℕ} {rel : Profile → Profile → Prop}
    (C : JointBracketCover g h m n rel) (x y : Profile)
    (hx : GoodProfile g x) (hy : GoodProfile h y) (hr : rel x y) :
    ProfileBracket g x × ProfileBracket h y :=
  ⟨(C.covers x y hx hy hr).choose, (C.covers x y hx hy hr).choose_spec.choose⟩

noncomputable def JointBracketCover.label {g h m n : ℕ} {rel : Profile → Profile → Prop}
    (C : JointBracketCover g h m n rel) (x y : Profile)
    (hx : GoodProfile g x) (hy : GoodProfile h y) (hr : rel x y) : Fin C.codes.card :=
  C.codes.equivFin ⟨(restrictProfile (C.picks x y hx hy hr).1.low m,
    restrictProfile (C.picks x y hx hy hr).2.low n),
    (C.covers x y hx hy hr).choose_spec.choose_spec⟩

theorem JointBracketCover.label_sound {g h m n : ℕ} {rel : Profile → Profile → Prop}
    (C : JointBracketCover g h m n rel) {x y x' y' : Profile}
    (hx : GoodProfile g x) (hy : GoodProfile h y) (hr : rel x y)
    (hx' : GoodProfile g x') (hy' : GoodProfile h y') (hr' : rel x' y')
    (he : C.label x y hx hy hr = C.label x' y' hx' hy' hr') :
    (∀ i : Fin 27, m.testBit i.val = true →
      (C.picks x y hx hy hr).1.select true i = (C.picks x' y' hx' hy' hr').1.select true i) ∧
    (∀ i : Fin 27, n.testBit i.val = true →
      (C.picks x y hx hy hr).2.select true i = (C.picks x' y' hx' hy' hr').2.select true i) := by
  have hh := congrArg Subtype.val (C.codes.equivFin.injective he)
  constructor
  · intro i hi
    exact restrictProfile_at (congrArg Prod.fst hh) i hi
  · intro i hi
    exact restrictProfile_at (congrArg Prod.snd hh) i hi

end
end Graham
