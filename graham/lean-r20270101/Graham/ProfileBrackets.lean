import Graham.MaskedReplacement

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def FullPosition (i : Fin 27) : Prop :=
  ∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0

instance (i : Fin 27) : Decidable (FullPosition i) := by
  unfold FullPosition
  infer_instance

/-- A feasible profile may be bracketed by feasible profiles that differ
    only on full-support positions. -/
structure ProfileBracket (g : ℕ) (x : Profile) where
  low : Profile
  high : Profile
  lowGood : GoodProfile g low
  highGood : GoodProfile g high
  lowLe : ∀ i, low i = true → x i = true
  leHigh : ∀ i, x i = true → high i = true
  lowOutside : ∀ i, ¬ FullPosition i → low i = x i
  highOutside : ∀ i, ¬ FullPosition i → high i = x i

def ProfileBracket.select {g : ℕ} {x : Profile} (b : ProfileBracket g x) (e : Bool) :
    Profile := if e then b.low else b.high

theorem ProfileBracket.select_good {g : ℕ} {x : Profile} (b : ProfileBracket g x) (e : Bool) :
    GoodProfile g (b.select e) := by
  cases e
  · exact b.highGood
  · exact b.lowGood

theorem ProfileBracket.select_outside {g : ℕ} {x : Profile} (b : ProfileBracket g x)
    (e : Bool) (i : Fin 27) (hi : ¬ FullPosition i) : b.select e i = x i := by
  cases e
  · exact b.highOutside i hi
  · exact b.lowOutside i hi

theorem ProfileBracket.select_keep {g : ℕ} {x : Profile} (b : ProfileBracket g x)
    (e : Bool) (i : Fin 27) (hi : FullPosition i) (he : b.select e i = e) : x i = e := by
  cases e
  · cases hx : x i
    · rfl
    · have hh := b.leHigh i hx
      change b.high i = false at he
      rw [he] at hh
      contradiction
  · exact b.lowLe i he

/-- The bitwise restriction to the comparison mask. -/
def restrictProfile (x : Profile) (m : ℕ) : Profile := fun i => x i && m.testBit i.val

def ProfileBracket.code {g : ℕ} {x : Profile} (b : ProfileBracket g x) (m : ℕ) :
    Profile × Profile := (restrictProfile b.low m, restrictProfile b.high m)

theorem restrictProfile_at {x y : Profile} {m : ℕ}
    (h : restrictProfile x m = restrictProfile y m) (i : Fin 27)
    (hi : m.testBit i.val = true) : x i = y i := by
  have hh := congrFun h i
  simpa only [restrictProfile, hi, Bool.and_true] using hh

theorem ProfileBracket.select_agree {g m : ℕ} {x y : Profile}
    (a : ProfileBracket g x) (b : ProfileBracket g y)
    (h : a.code m = b.code m) (e : Bool) (i : Fin 27) (hi : m.testBit i.val = true) :
    a.select e i = b.select e i := by
  have hh : (restrictProfile a.low m, restrictProfile a.high m) =
      (restrictProfile b.low m, restrictProfile b.high m) := h
  cases e
  · have ht : restrictProfile a.high m = restrictProfile b.high m := congrArg Prod.snd hh
    exact restrictProfile_at ht i hi
  · have ht : restrictProfile a.low m = restrictProfile b.low m := congrArg Prod.fst hh
    exact restrictProfile_at ht i hi

/-- Apply bracket choices to the two vertical profiles of a masked witness.
    Horizontal profiles are left unchanged. -/
theorem masked_replace_of_brackets {g m : ℕ} {f : EdgeKey → Bool} {e : Bool}
    (hf : Local5 g m f) (hflat : ∀ s, horizontalProfile f s 26 = e)
    (b : (s : Bool) → ProfileBracket g (sliceFromKeys (f ∘ mergeKey m) s))
    (hb : (b false).code m = (b true).code m) :
    ∃ f' : EdgeKey → Bool, Local5 g m f' ∧
      (∀ s, horizontalProfile f' s = horizontalProfile f s) ∧
      ∀ s, sliceFromKeys f' s = (b s).select e := by
  apply local5_masked_replace hf hflat
  · intro s i hi
    exact (b s).select_outside e i hi
  · intro s i hi he
    exact (b s).select_keep e i hi he
  · intro s
    exact (b s).select_good e
  · intro i hi
    have hi' : m.testBit i.val = true := by
      simpa only [maskHas, tail_index_inverse] using hi
    exact (b false).select_agree (b true) hb e i hi' 

/-- Starting from an unmasked local witness, bracket replacement can create
    the agreement required by a mask. No agreement is assumed of the
    original vertical slices. -/
theorem masked_of_unmasked_brackets {g m : ℕ} {f : EdgeKey → Bool} {e : Bool}
    (hf : Local5 g 0 f) (hflat : ∀ s, horizontalProfile f s 26 = e)
    (b : (s : Bool) → ProfileBracket g (sliceFromKeys f s))
    (hb : (b false).code m = (b true).code m)
    (hm : ∀ d, maskHas m d = true → dirIndex d < 27) :
    ∃ f' : EdgeKey → Bool, Local5 g m f' ∧
      (∀ s, horizontalProfile f' s = horizontalProfile f s) ∧
      ∀ s, sliceFromKeys f' s = (b s).select e := by
  let z : Bool → Profile := fun s => (b s).select e
  have hn : ∀ s (i : Fin 27), (¬ ∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0) →
      z s i = f (.slice (tailDirs.getD i.val 0) s) := by
    intro s i hi
    exact (b s).select_outside e i hi
  have hk : ∀ s (i : Fin 27), (∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0) →
      z s i = e → f (.slice (tailDirs.getD i.val 0) s) = e := by
    intro s i hi he
    exact (b s).select_keep e i hi he
  have hz : ∀ i : Fin 27, m.testBit i.val = true → z false i = z true i :=
    fun i hi => (b false).select_agree (b true) hb e i hi
  let f' := replaceFull f z
  have hp : ∀ s, sliceFromKeys f' s = z s := replaceFull_profile f z hn
  have hflat0 : ∀ s, f (.horizontal (fun _ => 0) s) = e := by
    have hzero : tailDirs.getD 26 0 = (fun _ => 0 : Direction) := by native_decide
    intro s
    have hh := hflat s
    change f (.horizontal (tailDirs.getD 26 0) s) = e at hh
    rwa [hzero] at hh
  have hf' : Local5 g 0 f' := local5_replace_full_profiles hf
    (replaceFull_same f z) (replaceFull_keep hk) hflat0
    (fun s => by rw [hp]; exact (b s).select_good e)
  have hs : SameSliceProjection m f' := by
    intro d hd
    let i : Fin 27 := ⟨dirIndex d, hm d hd⟩
    have hi : tailDirs.getD i.val 0 = d := dirIndex_decode (hm d hd)
    have hh := hz i (show m.testBit i.val = true from hd)
    have h0 := congrFun (hp false) i
    have h1 := congrFun (hp true) i
    change f' (.slice (tailDirs.getD i.val 0) false) = z false i at h0
    change f' (.slice (tailDirs.getD i.val 0) true) = z true i at h1
    rw [hi] at h0 h1
    exact h0.trans (hh.trans h1.symm)
  refine ⟨f', local5_merge hs hf', ?_, hp⟩
  intro s
  rfl

/-- Starting from an unmasked local witness, bracket replacement can create
    the agreement required by a mask. No agreement is assumed of the
    original vertical slices. -/
theorem masked_of_unmasked_selections {g m : ℕ} {f : EdgeKey → Bool} {e : Bool}
    (hf : Local5 g 0 f) (hflat : ∀ s, horizontalProfile f s 26 = e)
    (b : (s : Bool) → ProfileBracket g (sliceFromKeys f s))
    (hz : ∀ i : Fin 27, m.testBit i.val = true →
      (b false).select e i = (b true).select e i)
    (hm : ∀ d, maskHas m d = true → dirIndex d < 27) :
    ∃ f' : EdgeKey → Bool, Local5 g m f' ∧
      (∀ s, horizontalProfile f' s = horizontalProfile f s) ∧
      ∀ s, sliceFromKeys f' s = (b s).select e := by
  let z : Bool → Profile := fun s => (b s).select e
  have hn : ∀ s (i : Fin 27), (¬ ∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0) →
      z s i = f (.slice (tailDirs.getD i.val 0) s) := by
    intro s i hi
    exact (b s).select_outside e i hi
  have hk : ∀ s (i : Fin 27), (∀ j : Fin 3, (tailDirs.getD i.val 0) j ≠ 0) →
      z s i = e → f (.slice (tailDirs.getD i.val 0) s) = e := by
    intro s i hi he
    exact (b s).select_keep e i hi he
  let f' := replaceFull f z
  have hp : ∀ s, sliceFromKeys f' s = z s := replaceFull_profile f z hn
  have hflat0 : ∀ s, f (.horizontal (fun _ => 0) s) = e := by
    have hzero : tailDirs.getD 26 0 = (fun _ => 0 : Direction) := by native_decide
    intro s
    have hh := hflat s
    change f (.horizontal (tailDirs.getD 26 0) s) = e at hh
    rwa [hzero] at hh
  have hf' : Local5 g 0 f' := local5_replace_full_profiles hf
    (replaceFull_same f z) (replaceFull_keep hk) hflat0
    (fun s => by rw [hp]; exact (b s).select_good e)
  have hs : SameSliceProjection m f' := by
    intro d hd
    let i : Fin 27 := ⟨dirIndex d, hm d hd⟩
    have hi : tailDirs.getD i.val 0 = d := dirIndex_decode (hm d hd)
    have hh := hz i (show m.testBit i.val = true from hd)
    have h0 := congrFun (hp false) i
    have h1 := congrFun (hp true) i
    change f' (.slice (tailDirs.getD i.val 0) false) = z false i at h0
    change f' (.slice (tailDirs.getD i.val 0) true) = z true i at h1
    rw [hi] at h0 h1
    exact h0.trans (hh.trans h1.symm)
  refine ⟨f', local5_merge hs hf', ?_, hp⟩
  intro s
  rfl

end Graham
