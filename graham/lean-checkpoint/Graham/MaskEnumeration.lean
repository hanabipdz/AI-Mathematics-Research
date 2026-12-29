import Graham.FastValidity

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Graham

def maskCovers (known mask : ℕ) : Prop := known &&& mask = mask

theorem maskCovers_iff (k m : ℕ) : maskCovers k m ↔
    ∀ i, m.testBit i = true → k.testBit i = true := by
  constructor
  · intro h i hi
    have hh := congrArg (fun n : ℕ => n.testBit i) h
    simpa only [Nat.testBit_land, hi, Bool.and_true] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    cases hi : m.testBit i with
    | false => simp
    | true => simp [h i hi]

theorem maskCovers_or (k a b : ℕ) :
    maskCovers k (a ||| b) ↔ maskCovers k a ∧ maskCovers k b := by
  simp only [maskCovers_iff, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨ha,hb⟩ i (hi|hi)
    · exact ha i hi
    · exact hb i hi

theorem maskCovers_pow (k i : ℕ) : maskCovers k (2^i) ↔ k.testBit i = true := by
  rw [maskCovers_iff]
  constructor
  · intro h
    exact h i (by simp)
  · intro h j hj
    rw [Nat.testBit_two_pow] at hj
    have he : i = j := of_decide_eq_true hj
    simpa [← he] using h

def sourceMask : List ColorSource → ℕ
  | [] => 0
  | .inl _ :: r => sourceMask r
  | .inr i :: r => 2^i.val ||| sourceMask r

def constantsMatch (c : Bool) : List ColorSource → Bool
  | [] => true
  | .inl b :: r => (b == c) && constantsMatch c r
  | .inr _ :: r => constantsMatch c r

theorem forced_all_mask (r : List ColorSource) (yes no : ℕ) (c : Bool) :
    r.all (forcedBit yes no c) = true ↔
      constantsMatch c r = true ∧ maskCovers (if c then yes else no) (sourceMask r) := by
  induction r with
  | nil => simp [sourceMask, constantsMatch, maskCovers]
  | cons s r ih =>
    cases s with
    | inl b =>
      simp only [List.all_cons, Bool.and_eq_true, forcedBit, constantsMatch,
        sourceMask, ih]
      tauto
    | inr i =>
      simp only [List.all_cons, Bool.and_eq_true, forcedBit, constantsMatch,
        sourceMask, maskCovers_or, maskCovers_pow, ih]
      tauto

def compileMasks (rs : List (List ColorSource)) : List (ℕ × Bool) :=
  rs.flatMap fun r => ([false,true] : List Bool).filterMap fun c =>
    if constantsMatch c r then some (sourceMask r,c) else none

def maskBlocked (cs : List (ℕ × Bool)) (yes no : ℕ) : Bool :=
  cs.any fun (m,c) => ((if c then yes else no) &&& m) == m

theorem maskBlocked_eq (rs : List (List ColorSource)) (yes no : ℕ) :
    maskBlocked (compileMasks rs) yes no = bitBlocked rs yes no := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨q,hq,hc⟩ := List.any_eq_true.mp h
    obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨c,hc',he⟩ := List.mem_filterMap.mp hq
    split at he
    next hm =>
      have he' : (sourceMask r,c) = q := Option.some.inj he
      subst q
      have hf : r.all (forcedBit yes no c) = true :=
        (forced_all_mask r yes no c).mpr ⟨hm,beq_iff_eq.mp hc⟩
      exact List.any_eq_true.mpr ⟨r,hr,List.any_eq_true.mpr ⟨c,hc',hf⟩⟩
    next => contradiction
  · intro h
    obtain ⟨r,hr,h⟩ := List.any_eq_true.mp h
    obtain ⟨c,hc,hh⟩ := List.any_eq_true.mp h
    obtain ⟨hm,hk⟩ := (forced_all_mask r yes no c).mp hh
    apply List.any_eq_true.mpr
    refine ⟨(sourceMask r,c),List.mem_flatMap.mpr ⟨r,hr,?_⟩,?_⟩
    · exact List.mem_filterMap.mpr ⟨c,hc,by simp [hm]⟩
    · exact beq_iff_eq.mpr hk

def maskEnumerate (g : ℕ) (cs : List (ℕ × Bool)) :
    List (Fin 27) → ℕ → ℕ → List ℕ
  | [], yes, no =>
      if maskBlocked cs yes no then []
      else if ruleCheck g (enumProfile yes) then [yes] else []
  | i :: rest, yes, no =>
      if maskBlocked cs yes no then []
      else maskEnumerate g cs rest yes (no ||| 2^i.val) ++
        maskEnumerate g cs rest (yes ||| 2^i.val) no

theorem maskEnumerate_eq (g : ℕ) (rs : List (List ColorSource))
    (is : List (Fin 27)) (yes no : ℕ) :
    maskEnumerate g (compileMasks rs) is yes no = bitEnumerate g rs is yes no := by
  induction is generalizing yes no with
  | nil => simp only [maskEnumerate, bitEnumerate, maskBlocked_eq]
  | cons i is ih => simp only [maskEnumerate, bitEnumerate, maskBlocked_eq, ih]

def maskProfiles (g : ℕ) : List ℕ :=
  maskEnumerate g (compileMasks (rules4 g)) (List.finRange 27) 0 0

theorem maskProfiles_eq (g : ℕ) : maskProfiles g = bitProfiles g :=
  maskEnumerate_eq _ _ _ _ _

theorem good_in_maskProfiles {g : ℕ} {x : Profile} (hx : GoodProfile g x) :
    ∃ n ∈ maskProfiles g, enumProfile n = x := by
  rw [maskProfiles_eq]
  exact good_in_bitProfiles hx

end Graham
