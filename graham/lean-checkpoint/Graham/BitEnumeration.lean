import Graham.FastEnumeration

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Graham

def enumProfile (n : ℕ) : Profile := fun i => n.testBit i.val

def forcedBit (yes no : ℕ) (c : Bool) : ColorSource → Bool
  | .inl b => b == c
  | .inr i => (if c then yes else no).testBit i.val

def bitBlocked (rs : List (List ColorSource)) (yes no : ℕ) : Bool :=
  rs.any fun r => ([false,true] : List Bool).any fun c => r.all (forcedBit yes no c)

def BitCompatible (x : Profile) (yes no : ℕ) : Prop :=
  (∀ i : Fin 27, yes.testBit i.val = true → x i = true) ∧
  (∀ i : Fin 27, no.testBit i.val = true → x i = false)

theorem forcedBit_sound {x : Profile} {yes no : ℕ} (h : BitCompatible x yes no)
    (c : Bool) (s : ColorSource) (hs : forcedBit yes no c s = true) :
    sourceEval x s = c := by
  cases s with
  | inl b => simpa [forcedBit, sourceEval] using hs
  | inr i =>
    cases c with
    | false => exact h.2 i hs
    | true => exact h.1 i hs

theorem goodProfile_no_forced {g : ℕ} {x : Profile} (hx : GoodProfile g x)
    {yes no : ℕ} (hc : BitCompatible x yes no) :
    bitBlocked (rules4 g) yes no = false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  obtain ⟨r,hr,hb⟩ := List.any_eq_true.mp hb
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨c,hc',hh⟩ := List.any_eq_true.mp hb
  have hh' : ∀ t ∈ rectSources g q, sourceEval x t = c := fun t ht =>
    forcedBit_sound hc c t (List.all_eq_true.mp hh t ht)
  rcases q with ⟨a,b,d,e⟩
  have h₁ := hh' (colorSource g (vertexNat4 a) (vertexNat4 b)) (by simp [rectSources])
  have h₂ := hh' (colorSource g (vertexNat4 a) (vertexNat4 d)) (by simp [rectSources])
  have h₃ := hh' (colorSource g (vertexNat4 a) (vertexNat4 e)) (by simp [rectSources])
  have h₄ := hh' (colorSource g (vertexNat4 b) (vertexNat4 d)) (by simp [rectSources])
  have h₅ := hh' (colorSource g (vertexNat4 b) (vertexNat4 e)) (by simp [rectSources])
  have h₆ := hh' (colorSource g (vertexNat4 d) (vertexNat4 e)) (by simp [rectSources])
  simp only [← color4_source] at h₁ h₂ h₃ h₄ h₅ h₆
  exact hx _ _ _ _ (rects4_valid _ hq)
    ⟨h₁.trans h₂.symm,h₁.trans h₃.symm,h₁.trans h₄.symm,
      h₁.trans h₅.symm,h₁.trans h₆.symm⟩

def bitEnumerate (g : ℕ) (rs : List (List ColorSource)) :
    List (Fin 27) → ℕ → ℕ → List ℕ
  | [], yes, no =>
      if bitBlocked rs yes no then []
      else if ruleCheck g (enumProfile yes) then [yes] else []
  | i :: rest, yes, no =>
      if bitBlocked rs yes no then []
      else bitEnumerate g rs rest yes (no ||| 2^i.val) ++
        bitEnumerate g rs rest (yes ||| 2^i.val) no

theorem bitCompatible_add_yes {x : Profile} {yes no : ℕ} (i : Fin 27)
    (h : BitCompatible x yes no) (hi : x i = true) :
    BitCompatible x (yes ||| 2^i.val) no := by
  refine ⟨?_,h.2⟩
  intro j hj
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hj
  rcases hj with hj|hj
  · exact h.1 j hj
  · have he : i = j := Fin.ext (of_decide_eq_true hj)
    simpa [he] using hi

theorem bitCompatible_add_no {x : Profile} {yes no : ℕ} (i : Fin 27)
    (h : BitCompatible x yes no) (hi : x i = false) :
    BitCompatible x yes (no ||| 2^i.val) := by
  refine ⟨h.1,?_⟩
  intro j hj
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hj
  rcases hj with hj|hj
  · exact h.2 j hj
  · have he : i = j := Fin.ext (of_decide_eq_true hj)
    simpa [he] using hi

/-- The two masks cover the indices already removed from the search list. -/
theorem bitEnumerate_complete {g : ℕ} {x : Profile} (hx : GoodProfile g x)
    (is : List (Fin 27)) (yes no : ℕ) (hc : BitCompatible x yes no)
    (hcover : ∀ i, i ∉ is → yes.testBit i.val = true ∨ no.testBit i.val = true) :
    ∃ n ∈ bitEnumerate g (rules4 g) is yes no, enumProfile n = x := by
  induction is generalizing yes no with
  | nil =>
    have he : enumProfile yes = x := by
      funext i
      rcases hcover i (by simp) with h|h
      · exact (hc.1 i h).symm ▸ h
      · have hh := hc.2 i h
        have hy : yes.testBit i.val = false := by
          cases ht : yes.testBit i.val
          · rfl
          · have := hc.1 i ht
            rw [hh] at this
            contradiction
        simpa only [enumProfile, hh] using hy
    refine ⟨yes,?_,he⟩
    simp [bitEnumerate, goodProfile_no_forced hx hc, he, (ruleCheck_iff _ _).mpr hx]
  | cons i rest ih =>
    have hcover' (j : Fin 27) (hj : j ∉ rest) (hne : j ≠ i) :
        yes.testBit j.val = true ∨ no.testBit j.val = true :=
      hcover j (by simp [hj,hne])
    have hb := goodProfile_no_forced hx hc
    cases hi : x i with
    | false =>
      have hh : ∀ j, j ∉ rest → yes.testBit j.val = true ∨
          (no ||| 2^i.val).testBit j.val = true := by
        intro j hj
        by_cases he : j = i
        · subst j
          exact Or.inr (by simp [Nat.testBit_or, Nat.testBit_two_pow_self])
        · rcases hcover' j hj he with h|h
          · exact Or.inl h
          · exact Or.inr (by simp [Nat.testBit_or,h])
      obtain ⟨n,hn,he⟩ := ih _ _ (bitCompatible_add_no i hc hi) hh
      exact ⟨n,by simp [bitEnumerate,hb,List.mem_append,hn],he⟩
    | true =>
      have hh : ∀ j, j ∉ rest → (yes ||| 2^i.val).testBit j.val = true ∨
          no.testBit j.val = true := by
        intro j hj
        by_cases he : j = i
        · subst j
          exact Or.inl (by simp [Nat.testBit_or, Nat.testBit_two_pow_self])
        · rcases hcover' j hj he with h|h
          · exact Or.inl (by simp [Nat.testBit_or,h])
          · exact Or.inr h
      obtain ⟨n,hn,he⟩ := ih _ _ (bitCompatible_add_yes i hc hi) hh
      exact ⟨n,by simp [bitEnumerate,hb,List.mem_append,hn],he⟩

def bitProfiles (g : ℕ) : List ℕ :=
  bitEnumerate g (rules4 g) (List.finRange 27) 0 0

theorem good_in_bitProfiles {g : ℕ} {x : Profile} (hx : GoodProfile g x) :
    ∃ n ∈ bitProfiles g, enumProfile n = x := by
  apply bitEnumerate_complete hx _ _ _
  · exact ⟨fun i h => by simp at h, fun i h => by simp at h⟩
  · intro i hi
    exact (hi (List.mem_finRange i)).elim

end Graham
