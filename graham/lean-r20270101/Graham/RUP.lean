import Graham.Profiles

noncomputable section
open scoped BigOperators
namespace Graham

abbrev Lit := ℕ × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause

def negate (l : Lit) : Lit := (l.1, !l.2)
def litTrue (σ : ℕ → Bool) (l : Lit) : Prop := σ l.1 = l.2
def Sat (σ : ℕ → Bool) (f : CNF) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, litTrue σ l
def Unsat (f : CNF) : Prop := ∀ σ, ¬ Sat σ f

def simplifyBy (l : Lit) (f : CNF) : CNF :=
  (f.filter fun c => !(c.contains l)).map
    (fun c => c.filter fun k => k != negate l)

/-- Unit propagation, with a fuel bound. A positive answer is a conflict. -/
def unitConflict : ℕ → CNF → Bool
  | 0, _ => false
  | k+1, f =>
    if f.any List.isEmpty then true
    else match f.find? (fun c => c.length == 1) with
      | some [l] => unitConflict k (simplifyBy l f)
      | _ => false

def rup (fuel : ℕ) (f : CNF) (c : Clause) : Bool :=
  unitConflict fuel (c.map (fun l => [negate l]) ++ f.map List.dedup)

def replay (fuel : ℕ) : CNF → List Clause → Bool
  | _, [] => false
  | f, c :: cs =>
    if rup fuel f c then
      if c = [] then true else replay fuel (c :: f) cs
    else false

-- The compact textual trace format uses commas within clauses and semicolons
-- between clauses. The token 0 denotes the empty clause.
def parseLit (s : String) : Lit :=
  let z := s.toInt?.getD 0
  (z.natAbs, decide (0 < z))

def parseClause (s : String) : Clause :=
  if s = "0" then [] else (s.splitOn ",").map parseLit

def parseTrace (s : String) : List Clause :=
  (s.splitOn ";").map parseClause

theorem litTrue_negate (σ : ℕ → Bool) (l : Lit) :
    litTrue σ (negate l) ↔ ¬ litTrue σ l := by
  rcases l with ⟨n, b⟩
  cases h : σ n <;> cases b <;> simp [litTrue, negate, h]

theorem sat_simplify {σ : ℕ → Bool} {f : CNF} {l : Lit}
    (hs : Sat σ f) (hl : litTrue σ l) : Sat σ (simplifyBy l f) := by
  intro c hc
  unfold simplifyBy at hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  have hd' := (List.mem_filter.mp hd).1
  obtain ⟨k, hk, hkt⟩ := hs d hd'
  have hkn : k ≠ negate l := by
    intro he
    subst k
    exact ((litTrue_negate σ l).mp hkt) hl
  exact ⟨k, List.mem_filter.mpr ⟨hk, by simpa using hkn⟩, hkt⟩

theorem unitConflict_sound {fuel : ℕ} {f : CNF}
    (h : unitConflict fuel f = true) : Unsat f := by
  induction fuel generalizing f with
  | zero => simp [unitConflict] at h
  | succ k ih =>
    intro σ hs
    by_cases he : f.any List.isEmpty = true
    · obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp he
      have hnil := List.isEmpty_iff.mp hce
      subst c
      obtain ⟨l, hl, _⟩ := hs [] hc
      simp at hl
    · cases hf : f.find? (fun c => c.length == 1) with
      | none => simp [unitConflict, he, hf] at h
      | some c =>
        cases c with
        | nil => simp [unitConflict, he, hf] at h
        | cons l rest =>
          cases rest with
          | cons l' rest => simp [unitConflict, he, hf] at h
          | nil =>
            have hh : unitConflict k (simplifyBy l f) = true := by
              simpa [unitConflict, he, hf] using h
            have hm : [l] ∈ f := List.mem_of_find?_eq_some hf
            obtain ⟨z, hz, hzt⟩ := hs [l] hm
            have hz' : z = l := by simpa using hz
            subst z
            exact ih hh σ (sat_simplify hs hzt)

theorem rup_add {fuel : ℕ} {f : CNF} {c : Clause}
    (h : rup fuel f c = true) (σ : ℕ → Bool) (hs : Sat σ f) :
    ∃ l ∈ c, litTrue σ l := by
  classical
  by_contra hn
  have hc : ∀ l ∈ c, litTrue σ (negate l) := by
    intro l hl
    apply (litTrue_negate σ l).mpr
    intro ht
    exact hn ⟨l, hl, ht⟩
  have hf : Sat σ (c.map (fun l => [negate l]) ++ f.map List.dedup) := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hd
      exact ⟨negate l, by simp, hc l hl⟩
    · obtain ⟨e, he, heq⟩ := List.mem_map.mp hd
      subst d
      obtain ⟨l, hl, hlt⟩ := hs e he
      exact ⟨l, List.mem_dedup.mpr hl, hlt⟩
  exact unitConflict_sound (show unitConflict fuel _ = true from h) σ hf

theorem replay_sound {fuel : ℕ} {f : CNF} {cs : List Clause}
    (h : replay fuel f cs = true) : Unsat f := by
  classical
  induction cs generalizing f with
  | nil => simp [replay] at h
  | cons c cs ih =>
    by_cases hc : rup fuel f c = true
    · by_cases he : c = []
      · subst c
        intro σ hs
        obtain ⟨l, hl, _⟩ := rup_add hc σ hs
        simp at hl
      · have hh : replay fuel (c :: f) cs = true := by
          simpa [replay, hc, he] using h
        have hi := ih hh
        intro σ hs
        apply hi σ
        intro d hd
        rcases List.mem_cons.mp hd with hd | hd
        · subst d
          exact rup_add hc σ hs
        · exact hs d hd
    · simp [replay, hc] at h

structure Cover where
  bit : Bool
  mask : ℕ
  denominator : ℕ
  labels : List (List ℕ)
  weights : List ℕ
  bound : ℕ
  traces : List String

structure BaseData where
  g : ℕ
  compareMask : ℕ
  nVars : ℕ
  formula : CNF
  horizontal0 : List ℕ
  horizontal1 : List ℕ
  covers : List Cover

def selection (arr : List ℕ) (h start : ℕ) (labels : List ℕ) : CNF :=
  let selectors := (List.range labels.length).map (fun j => (start+j, true))
  [selectors] ++ (List.range labels.length).flatMap (fun j =>
    (List.finRange 27).filterMap fun i =>
      if h.testBit i.val then
        some [(start+j, false), (arr.getD i.val 0, (labels.getD j 0).testBit i.val)]
      else none)

def augmented (b : BaseData) (c : Cover) (j : ℕ) : CNF :=
  let labels := c.labels.getD j []
  b.formula ++ [[(b.horizontal0.getD 26 0, c.bit)]] ++
    selection b.horizontal0 c.mask (b.nVars+1) labels ++
    [[(b.horizontal1.getD 26 0, c.bit)]] ++
    selection b.horizontal1 c.mask (b.nVars+1+labels.length) labels

def TraceAccepted (b : BaseData) : Prop :=
  ∀ c ∈ b.covers, ∀ j : Fin c.labels.length,
    replay (b.nVars + 2 * (c.labels.getD j.val []).length + 1)
      (augmented b c j.val) (parseTrace (c.traces.getD j.val "")) = true

/-- Bounds on the base variables keep selector variables fresh. -/
structure Corresponds (b : BaseData) : Prop where
  formulaBound : ∀ c ∈ b.formula, ∀ l ∈ c, l.1 ≤ b.nVars
  horizontalBound0 : ∀ i : Fin 27, b.horizontal0.getD i.val 0 ≤ b.nVars
  horizontalBound1 : ∀ i : Fin 27, b.horizontal1.getD i.val 0 ≤ b.nVars
  realize : ∀ f : EdgeKey → Bool, Local5 b.g b.compareMask f →
    ∃ σ : ℕ → Bool, Sat σ b.formula ∧
      ∀ j : Fin 27, σ (b.horizontal0.getD j.val 0) = horizontalProfile f false j ∧
                    σ (b.horizontal1.getD j.val 0) = horizontalProfile f true j

def NoDouble (b : BaseData) (c : Cover) (j : ℕ) : Prop :=
  ∀ f : EdgeKey → Bool, Local5 b.g b.compareMask f →
    horizontalProfile f false 26 = c.bit →
    horizontalProfile f true 26 = c.bit →
    project (horizontalProfile f false) c.mask ∈ c.labels.getD j [] →
    project (horizontalProfile f true) c.mask ∈ c.labels.getD j [] → False

theorem sat_append_iff (σ : ℕ → Bool) (a b : CNF) :
    Sat σ (a ++ b) ↔ Sat σ a ∧ Sat σ b := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
      fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨ha,hb⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ha c hc
    · exact hb c hc

theorem sat_singleton_iff (σ : ℕ → Bool) (l : Lit) :
    Sat σ [[l]] ↔ litTrue σ l := by
  constructor
  · intro h
    obtain ⟨k,hk,ht⟩ := h [l] (by simp)
    have : k = l := by simpa using hk
    simpa [this] using ht
  · intro h c hc
    have : c = [l] := by simpa using hc
    subst c
    exact ⟨l, by simp, h⟩

theorem sat_selection {σ : ℕ → Bool} {arr labels : List ℕ} {mask start k : ℕ}
    {x : Profile} (hk : k < labels.length)
    (hs : ∀ j < labels.length, σ (start+j) = (j == k))
    (ha : ∀ i : Fin 27, σ (arr.getD i.val 0) = x i)
    (hx : ∀ i : Fin 27, mask.testBit i.val = true →
      (labels.getD k 0).testBit i.val = x i) :
    Sat σ (selection arr mask start labels) := by
  intro c hc
  unfold selection at hc
  rcases List.mem_append.mp hc with hc | hc
  · have he : c = (List.range labels.length).map (fun j => (start+j, true)) := by
      simpa using hc
    subst c
    exact ⟨(start+k,true), List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩,
      hs k hk |>.trans (by simp)⟩
  · obtain ⟨j,hj,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp hc
    have hj' := List.mem_range.mp hj
    by_cases hm : mask.testBit i.val = true
    · simp only [hm, ↓reduceIte, Option.some.injEq] at he
      subst c
      by_cases hjk : j = k
      · subst j
        exact ⟨(arr.getD i.val 0, (labels.getD k 0).testBit i.val), by simp,
          (ha i).trans (hx i hm).symm⟩
      · exact ⟨(start+j,false), by simp,
          (hs j hj').trans (by simp [hjk])⟩
    · simp [hm] at he

/-- Extend a satisfying base assignment with the two independent selectors. -/
theorem augmented_realized {b : BaseData} (hc : Corresponds b)
    {c : Cover} {j : ℕ} (f : EdgeKey → Bool)
    (hf : Local5 b.g b.compareMask f)
    (h0 : horizontalProfile f false 26 = c.bit)
    (h1 : horizontalProfile f true 26 = c.bit)
    (ha : project (horizontalProfile f false) c.mask ∈ c.labels.getD j [])
    (hb : project (horizontalProfile f true) c.mask ∈ c.labels.getD j []) :
    ∃ σ, Sat σ (augmented b c j) := by
  classical
  obtain ⟨σ,hσ,harr⟩ := hc.realize f hf
  let ls := c.labels.getD j []
  obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem (show project (horizontalProfile f false) c.mask ∈ ls from ha)
  obtain ⟨m, hm, hm'⟩ := List.getElem_of_mem (show project (horizontalProfile f true) c.mask ∈ ls from hb)
  have hk'' : ls.getD k 0 = project (horizontalProfile f false) c.mask := by
    rw [List.getD_eq_getElem _ _ hk, hk']
  have hm'' : ls.getD m 0 = project (horizontalProfile f true) c.mask := by
    rw [List.getD_eq_getElem _ _ hm, hm']
  let start := b.nVars+1
  let next := start+ls.length
  let τ : ℕ → Bool := fun n =>
    if n = start+k ∨ n = next+m then true
    else if start ≤ n ∧ n < next+ls.length then false else σ n
  have hbase : ∀ n ≤ b.nVars, τ n = σ n := by
    intro n hn
    have : n ≠ start+k ∧ n ≠ next+m ∧ ¬ (start ≤ n ∧ n < next+ls.length) := by
      dsimp [start, next] at *
      omega
    simp only [τ, this.1, this.2.1, or_self, if_false, this.2.2]
  have hs0 : ∀ i < ls.length, τ (start+i) = (i == k) := by
    intro i hi
    have hn : start+i ≠ next+m := by dsimp [next]; omega
    have hh : start ≤ start+i ∧ start+i < next+ls.length := by
      dsimp [next]; omega
    by_cases hik : i = k
    · subst i
      simp [τ]
    · have : start+i ≠ start+k := by omega
      simp [τ, this, hn, hh, hik]
  have hs1 : ∀ i < ls.length, τ (next+i) = (i == m) := by
    intro i hi
    have hn : next+i ≠ start+k := by dsimp [next]; omega
    have hh : start ≤ next+i ∧ next+i < next+ls.length := by
      dsimp [next]; omega
    by_cases him : i = m
    · subst i
      simp [τ]
    · have : next+i ≠ next+m := by omega
      simp [τ, hn, this, hh, him]
  have hform : Sat τ b.formula := by
    intro d hd
    obtain ⟨l,hl,ht⟩ := hσ d hd
    exact ⟨l,hl, by simpa [litTrue, hbase _ (hc.formulaBound d hd l hl)] using ht⟩
  have hA : ∀ i : Fin 27, τ (b.horizontal0.getD i.val 0) = horizontalProfile f false i :=
    fun i => (hbase _ (hc.horizontalBound0 i)).trans (harr i).1
  have hB : ∀ i : Fin 27, τ (b.horizontal1.getD i.val 0) = horizontalProfile f true i :=
    fun i => (hbase _ (hc.horizontalBound1 i)).trans (harr i).2
  have hsel0 : Sat τ (selection b.horizontal0 c.mask start ls) := by
    apply sat_selection hk hs0 hA
    intro i hi
    rw [hk'', project_testBit]
    simp [hi]
  have hsel1 : Sat τ (selection b.horizontal1 c.mask next ls) := by
    apply sat_selection hm hs1 hB
    intro i hi
    rw [hm'', project_testBit]
    simp [hi]
  refine ⟨τ, ?_⟩
  simp only [augmented, sat_append_iff, sat_singleton_iff]
  refine ⟨⟨⟨⟨hform, ?_⟩, hsel0⟩, ?_⟩, hsel1⟩
  · exact (hA 26).trans h0
  · exact (hB 26).trans h1

theorem noDouble_of_replay {b : BaseData} (hc : Corresponds b)
    (hr : TraceAccepted b) {c : Cover} (hc' : c ∈ b.covers)
    (j : Fin c.labels.length) : NoDouble b c j.val := by
  intro f hf h0 h1 ha hb
  obtain ⟨σ, hσ⟩ := augmented_realized hc f hf h0 h1 ha hb
  exact replay_sound (hr c hc' j) σ hσ

end Graham
