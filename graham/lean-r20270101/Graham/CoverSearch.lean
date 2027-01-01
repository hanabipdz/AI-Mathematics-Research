import Graham.AxisTransport
import Graham.RawExhaustive
import Graham.Semantics

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Graham

def rects4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (12,15,14,13),
  (8,11,10,9),
  (4,7,6,5),
  (0,3,2,1),
  (10,15,14,11),
  (8,13,12,9),
  (2,7,6,3),
  (0,5,4,1),
  (9,15,13,11),
  (8,14,12,10),
  (1,7,5,3),
  (0,6,4,2),
  (10,13,14,9),
  (8,15,12,11),
  (2,5,6,1),
  (0,7,4,3),
  (12,11,9,14),
  (8,15,13,10),
  (4,3,1,6),
  (0,7,5,2),
  (12,11,10,13),
  (8,15,14,9),
  (4,3,2,5),
  (0,7,6,1),
  (6,15,14,7),
  (4,13,12,5),
  (2,11,10,3),
  (0,9,8,1),
  (5,15,13,7),
  (4,14,12,6),
  (1,11,9,3),
  (0,10,8,2),
  (6,13,14,5),
  (4,15,12,7),
  (2,9,10,1),
  (0,11,8,3),
  (3,15,11,7),
  (2,14,10,6),
  (1,13,9,5),
  (0,12,8,4),
  (6,11,14,3),
  (4,9,12,1),
  (2,15,10,7),
  (0,13,8,5),
  (5,11,13,3),
  (4,10,12,2),
  (1,15,9,7),
  (0,14,8,6),
  (6,9,14,1),
  (4,11,12,3),
  (2,13,10,5),
  (0,15,8,7),
  (12,7,5,14),
  (8,3,1,10),
  (4,15,13,6),
  (0,11,9,2),
  (10,7,3,14),
  (8,5,1,12),
  (2,15,11,6),
  (0,13,9,4),
  (12,3,5,10),
  (8,7,1,14),
  (4,11,13,2),
  (0,15,9,6),
  (12,7,6,13),
  (8,3,2,9),
  (4,15,14,5),
  (0,11,10,1),
  (9,7,3,13),
  (8,6,2,12),
  (1,15,11,5),
  (0,14,10,4),
  (12,3,6,9),
  (8,7,2,13),
  (4,11,14,1),
  (0,15,10,5),
  (10,5,1,14),
  (8,7,3,12),
  (2,13,9,6),
  (0,15,11,4),
  (10,7,6,11),
  (8,5,4,9),
  (2,15,14,3),
  (0,13,12,1),
  (9,7,5,11),
  (8,6,4,10),
  (1,15,13,3),
  (0,14,12,2),
  (10,5,6,9),
  (8,7,4,11),
  (2,13,14,1),
  (0,15,12,3),
  (12,3,1,14),
  (8,7,5,10),
  (4,11,9,6),
  (0,15,13,2),
  (12,3,2,13),
  (8,7,6,9),
  (4,11,10,5),
  (0,15,14,1)
]

def rectSources (g : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : List ColorSource :=
  let (a,b,c,d) := q
  let A := vertexNat4 a
  let B := vertexNat4 b
  let C := vertexNat4 c
  let D := vertexNat4 d
  [colorSource g A B, colorSource g A C, colorSource g A D,
   colorSource g B C, colorSource g B D, colorSource g C D]

def rules4 (g : ℕ) := rects4.map (rectSources g)

theorem rects4_valid : ∀ q ∈ rects4,
    Rect (vertexNat4 q.1) (vertexNat4 q.2.1) (vertexNat4 q.2.2.1) (vertexNat4 q.2.2.2) := by
  native_decide

abbrev PartialProfile := Fin 27 → Option Bool

def Extends (x : Profile) (s : PartialProfile) : Prop :=
  ∀ i v, s i = some v → x i = v

def partialEval (s : PartialProfile) : ColorSource → Option Bool
  | .inl b => some b
  | .inr i => s i

def fillProfile (s : PartialProfile) : Profile := fun i => (s i).getD false

theorem partialEval_sound {x : Profile} {s : PartialProfile}
    (h : Extends x s) {t : ColorSource} {b : Bool}
    (ht : partialEval s t = some b) : sourceEval x t = b := by
  cases t with
  | inl c => simpa [partialEval, sourceEval] using ht
  | inr i => exact h i b ht

def ruleForced (s : PartialProfile) (r : List ColorSource) : Bool :=
  (r.all fun t => partialEval s t == some false) ||
  (r.all fun t => partialEval s t == some true)

def blocked (rs : List (List ColorSource)) (s : PartialProfile) : Bool :=
  rs.any (ruleForced s)

theorem blocked_sound {g : ℕ} {x : Profile} {s : PartialProfile}
    (hx : GoodProfile g x) (he : Extends x s) : blocked (rules4 g) s = false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  obtain ⟨r,hr,hf⟩ := List.any_eq_true.mp hb
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  have hh : ∃ b : Bool, ∀ t ∈ rectSources g q, partialEval s t = some b := by
    rcases Bool.or_eq_true_iff.mp hf with hf|hf
    · exact ⟨false, fun t ht => by simpa using List.all_eq_true.mp hf t ht⟩
    · exact ⟨true, fun t ht => by simpa using List.all_eq_true.mp hf t ht⟩
  obtain ⟨b,hb⟩ := hh
  rcases q with ⟨a,c,d,e⟩
  have hq' := rects4_valid _ hq
  have hc (t : ColorSource) (ht : t ∈ rectSources g (a,c,d,e)) :
      sourceEval x t = b := partialEval_sound he (hb t ht)
  have hab := hc (colorSource g (vertexNat4 a) (vertexNat4 c)) (by simp [rectSources])
  have had := hc (colorSource g (vertexNat4 a) (vertexNat4 d)) (by simp [rectSources])
  have hae := hc (colorSource g (vertexNat4 a) (vertexNat4 e)) (by simp [rectSources])
  have hcd := hc (colorSource g (vertexNat4 c) (vertexNat4 d)) (by simp [rectSources])
  have hce := hc (colorSource g (vertexNat4 c) (vertexNat4 e)) (by simp [rectSources])
  have hde := hc (colorSource g (vertexNat4 d) (vertexNat4 e)) (by simp [rectSources])
  simp only [← color4_source] at hab had hae hcd hce hde
  exact hx _ _ _ _ hq' ⟨hab.trans had.symm, hab.trans hae.symm,
    hab.trans hcd.symm, hab.trans hce.symm, hab.trans hde.symm⟩

def CoverDone (b : BaseData) (s : PartialProfile) : Prop :=
  ∀ c ∈ b.covers, s 26 = some (!c.bit) ∨
    (∀ i : Fin 27, c.mask.testBit i.val = true → (s i).isSome = true) ∧
    c.denominator ≤ ∑ j : Fin c.labels.length,
      if project (fillProfile s) c.mask ∈ c.labels.getD j.val []
      then c.weights.getD j.val 0 else 0

instance coverDoneDecidable (b : BaseData) (s : PartialProfile) :
    Decidable (CoverDone b s) := by unfold CoverDone; infer_instance

theorem project_of_extends {x : Profile} {s : PartialProfile} (he : Extends x s)
    {m : ℕ} (hm : ∀ i : Fin 27, m.testBit i.val = true → (s i).isSome = true) :
    project x m = project (fillProfile s) m := by
  unfold project
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : m.testBit i.val = true
  · have hh := hm i h
    cases hs : s i with
    | none => simp [hs] at hh
    | some b => simp [h, fillProfile, hs, he i b hs]
  · have hf : m.testBit i.val = false := Bool.eq_false_iff.mpr h
    simp [hf]

theorem coverDone_sound {b : BaseData} {s : PartialProfile} {x : Profile}
    (h : CoverDone b s) (he : Extends x s) :
    ∀ c ∈ b.covers, x 26 = c.bit →
      c.denominator ≤ ∑ j : Fin c.labels.length,
        if project x c.mask ∈ c.labels.getD j.val [] then c.weights.getD j.val 0 else 0 := by
  intro c hc hx
  rcases h c hc with hb|⟨hm,hw⟩
  · have hh := he 26 (!c.bit) hb
    rw [hx] at hh
    cases hc' : c.bit <;> simp [hc'] at hh
  · rwa [project_of_extends he hm]

def unknowns (s : PartialProfile) (r : List ColorSource) : List (Fin 27) :=
  (r.filterMap fun t => match t with
    | .inl _ => none
    | .inr i => if (s i).isNone then some i else none).eraseDups

def candidates (s : PartialProfile) (rs : List (List ColorSource)) :
    List (Fin 27 × ℕ) :=
  rs.flatMap fun r => [false,true].filterMap fun b =>
    if r.any (fun t => partialEval s t == some (!b)) then none
    else let us := unknowns s r
         us.head?.map (fun i => (i,us.length))

def chooseUnknown (s : PartialProfile) (rs : List (List ColorSource)) : Fin 27 :=
  let best := (candidates s rs).foldl
    (fun acc c => match acc with
      | none => some c
      | some d => if c.2 < d.2 then some c else some d) none
  match best with
  | some c => c.1
  | none => ((List.finRange 27).find? (fun i => (s i).isNone)).getD 0

def coverSearch (b : BaseData) (rs : List (List ColorSource)) :
    ℕ → PartialProfile → Bool
  | 0, s => blocked rs s || decide (CoverDone b s)
  | n+1, s => if blocked rs s then true else
      let i := chooseUnknown s rs
      coverSearch b rs n (Function.update s i (some false)) &&
      coverSearch b rs n (Function.update s i (some true))

theorem extends_update {x : Profile} {s : PartialProfile}
    (he : Extends x s) (i : Fin 27) :
    Extends x (Function.update s i (some (x i))) := by
  intro j v hj
  by_cases h : j = i
  · subst j
    simpa using hj
  · exact he j v (by simpa [Function.update_of_ne h] using hj)

theorem coverSearch_sound {b : BaseData} {x : Profile}
    (hx : GoodProfile b.g x) (n : ℕ) (s : PartialProfile) (he : Extends x s)
    (h : coverSearch b (rules4 b.g) n s = true) :
    ∀ c ∈ b.covers, x 26 = c.bit →
      c.denominator ≤ ∑ j : Fin c.labels.length,
        if project x c.mask ∈ c.labels.getD j.val [] then c.weights.getD j.val 0 else 0 := by
  induction n generalizing s with
  | zero =>
    have hh := blocked_sound hx he
    have hd : CoverDone b s := by
      simpa [coverSearch, hh] using h
    exact coverDone_sound hd he
  | succ n ih =>
    by_cases hb : blocked (rules4 b.g) s = true
    · exact (Bool.noConfusion ((blocked_sound hx he).symm.trans hb))
    · let i := chooseUnknown s (rules4 b.g)
      have hh : coverSearch b (rules4 b.g) n (Function.update s i (some false)) = true ∧
          coverSearch b (rules4 b.g) n (Function.update s i (some true)) = true := by
        simpa [coverSearch, hb, i, Bool.and_eq_true] using h
      cases hi : x i with
      | false =>
        exact ih _ (by simpa [hi] using extends_update he i) hh.1
      | true =>
        exact ih _ (by simpa [hi] using extends_update he i) hh.2

def emptyProfile : PartialProfile := fun _ => none

theorem empty_extends (x : Profile) : Extends x emptyProfile := by
  intro i b h
  simp [emptyProfile] at h

def CoverArithmetic (b : BaseData) : Prop :=
  ∀ c ∈ b.covers, 0 < c.denominator ∧ c.weights.length = c.labels.length ∧
    c.bound = c.weights.sum / c.denominator

instance coverArithmeticDecidable (b : BaseData) : Decidable (CoverArithmetic b) := by
  unfold CoverArithmetic
  infer_instance

def CoverSearchValid (b : BaseData) : Prop :=
  CoverArithmetic b ∧ coverSearch b (rules4 b.g) 27 emptyProfile = true

instance coverSearchValidDecidable (b : BaseData) : Decidable (CoverSearchValid b) := by
  unfold CoverSearchValid
  infer_instance

theorem coverCorrect_of_search {b : BaseData} (h : CoverSearchValid b)
    {c : Cover} (hc : c ∈ b.covers) : CoverCorrect b c := by
  obtain ⟨hd,hl,hb⟩ := h.1 c hc
  refine ⟨hd,hl,hb,?_⟩
  intro x hx he
  exact coverSearch_sound hx 27 emptyProfile (empty_extends x) h.2 c hc he

end Graham
