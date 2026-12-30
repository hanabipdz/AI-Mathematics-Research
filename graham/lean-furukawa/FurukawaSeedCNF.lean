import Graham.FurukawaNormalize
import Graham.LRATSupport

namespace GrahamFurukawa
open Graham

def axisId : Fin 6 → ℕ := ![242, 80, 26, 8, 2, 0]

theorem seed_axis (c : VectorColor) (i : Fin 6) :
    seedColour c (axisId i) = c (axis i) := by
  have h : ∀ i : Fin 6,
      direction (seedRep (axisId i)).1 (seedRep (axisId i)).2 = axis i := by
    native_decide
  exact congrArg c (h i)

def seedClause (r : SeedRow) (b : Bool) : Clause :=
  (([r.i, r.j, r.k, r.l] : List ℕ).mergeSort (· ≤ ·)).map fun i => (i,b)

abbrev Quad := Fin 6 × Fin 6 × Fin 6 × Fin 6

def axisQuads : List Quad :=
  (List.finRange 6).flatMap fun i =>
    (List.finRange 6).flatMap fun j =>
      (List.finRange 6).flatMap fun k =>
        (List.finRange 6).filterMap fun l =>
          if i < j ∧ j < k ∧ k < l then some (i,j,k,l) else none

def orderClause (i : Fin 5) : Clause :=
  [(axisId i.castSucc, false), (axisId i.succ, true)]

def quadClause (q : Quad) : Clause :=
  [(axisId q.1, false), (axisId q.2.1, false),
   (axisId q.2.2.1, false), (axisId q.2.2.2, false)]

def seedFormula : CNF :=
  (seedRows.flatMap fun r => [seedClause r true, seedClause r false]) ++
  ((List.finRange 5).map orderClause) ++ (axisQuads.map quadClause)

def seedAssignment (c : VectorColor) (n : ℕ) : Bool := seedColour c n

theorem seedAssignment_axis (c : VectorColor) (i : Fin 6) :
    seedAssignment c (axisId i) = c (axis i) := by
  simpa [seedAssignment] using seed_axis c i

theorem seedClause_sat {c : VectorColor} (hc : EvenColor c)
    (hn : ¬ HasMonoRect (vectorColor c)) (r : SeedRow) (hr : r ∈ seedRows)
    (b : Bool) : ∃ l ∈ seedClause r b, litTrue (seedAssignment c) l := by
  have hn' := row_not_mono hc hn r hr
  have hh : ∃ i ∈ ([r.i,r.j,r.k,r.l] : List ℕ), seedColour c i = b := by
    by_contra h
    have hi : seedColour c r.i ≠ b := fun he => h ⟨r.i, by simp, he⟩
    have hj : seedColour c r.j ≠ b := fun he => h ⟨r.j, by simp, he⟩
    have hk : seedColour c r.k ≠ b := fun he => h ⟨r.k, by simp, he⟩
    have hl : seedColour c r.l ≠ b := fun he => h ⟨r.l, by simp, he⟩
    cases h1 : seedColour c r.i <;> cases h2 : seedColour c r.j <;>
      cases h3 : seedColour c r.k <;> cases h4 : seedColour c r.l <;>
      cases b <;> simp_all
  obtain ⟨i,hi,he⟩ := hh
  refine ⟨(i,b), ?_, ?_⟩
  · unfold seedClause
    apply List.mem_map.mpr
    exact ⟨i, by simpa using hi, rfl⟩
  · simpa [litTrue, seedAssignment] using he

theorem orderClause_sat {c : VectorColor}
    (hs : UnitSorted (fun i => c (axis i))) (i : Fin 5) :
    ∃ l ∈ orderClause i, litTrue (seedAssignment c) l := by
  by_cases h : c (axis i.castSucc) = true
  · refine ⟨(axisId i.succ, true), by simp [orderClause], ?_⟩
    simpa [litTrue, seedAssignment_axis] using
      hs _ _ (show i.castSucc ≤ i.succ from Fin.castSucc_le_succ _) h
  · refine ⟨(axisId i.castSucc, false), by simp [orderClause], ?_⟩
    simpa [litTrue, seedAssignment_axis] using Bool.eq_false_iff.mpr h

theorem quadClause_sat {c : VectorColor}
    (hs : UnitSorted (fun i => c (axis i))) (hz : c (axis 2) = false)
    (i j k l : Fin 6) (hij : i < j) (hjk : j < k) (hkl : k < l) :
    ∃ a ∈ quadClause (i,j,k,l), litTrue (seedAssignment c) a := by
  have hi : c (axis i) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hil : i ≤ (2 : Fin 6) := by
      have := l.isLt
      omega
    have hh := hs _ _ hil ht
    change c (axis 2) = true at hh
    rw [hz] at hh
    cases hh
  refine ⟨(axisId i, false), by simp [quadClause], ?_⟩
  simpa [litTrue, seedAssignment_axis] using hi

theorem seedFormula_sat {c : VectorColor} (hc : EvenColor c)
    (hn : ¬ HasMonoRect (vectorColor c))
    (hs : UnitSorted (fun i => c (axis i))) (hz : c (axis 2) = false) :
    Sat (seedAssignment c) seedFormula := by
  intro cl hcl
  unfold seedFormula at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · rcases List.mem_append.mp hcl with hcl | hcl
    · obtain ⟨r,hr,hcl⟩ := List.mem_flatMap.mp hcl
      simp at hcl
      rcases hcl with hcl | hcl
      · subst cl; exact seedClause_sat hc hn r hr true
      · subst cl; exact seedClause_sat hc hn r hr false
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hcl
      exact orderClause_sat hs i
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hcl
    have hh : ∀ q ∈ axisQuads, q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧
        q.2.2.1 < q.2.2.2 := by native_decide
    obtain ⟨i,j,k,l⟩ := q
    obtain ⟨hij,hjk,hkl⟩ := hh (i,j,k,l) hq
    exact quadClause_sat hs hz i j k l hij hjk hkl

theorem vectorSeed_of_unsat (hu : Unsat seedFormula) : VectorSeed := by
  classical
  intro c hc
  by_contra hn
  obtain ⟨e,b,hs,hz⟩ := normalize_units (fun i => c (axis i))
  let d := permColor e b c
  have he (i : Fin 6) : d (axis i) = paint b (c (axis (e i))) := by
    simp only [d, permColor, permVec_axis]
  have hd : EvenColor d := permColor_even e b hc
  have hdn : ¬ HasMonoRect (vectorColor d) := fun h => hn (mono_of_permColor e b h)
  have hds : UnitSorted (fun i => d (axis i)) := by
    simpa only [he] using hs
  have hdz : d (axis 2) = false := (he 2).trans hz
  exact hu _ (seedFormula_sat hd hdn hds hdz)

end GrahamFurukawa

#print axioms GrahamFurukawa.vectorSeed_of_unsat
