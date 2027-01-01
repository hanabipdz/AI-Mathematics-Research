import GrahamR.PhysicalSingle

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Two consecutive slots use one choice of physical edges. -/
def jointEdges (s : JointSlot) : EdgeChoices := fun i b =>
  (edgeNumber.symm (if b = walkPattern s.1 i then s.2.1 i else jointNext s i)).val

theorem jointEdges_distinct (s : JointSlot) (i : Fin 3) (b : Bool) :
    (jointEdges s i b).1 ≠ (jointEdges s i b).2 :=
  ne_of_lt (edgeNumber.symm (if b = walkPattern s.1 i then s.2.1 i else jointNext s i)).property

theorem jointEdges_departing (s : JointSlot) (a : Tail) :
    walkPicked (jointEdges s) s.1 a = walkPicked (keyEdges s.2.1) s.1 a := by
  funext i
  simp only [walkPicked, jointEdges, keyEdges, ↓reduceIte]

theorem jointEdges_entering (s : JointSlot) (a : Tail) :
    walkPicked (jointEdges s) (s.1+1) a = walkPicked (keyEdges (jointNext s)) (s.1+1) a := by
  funext i
  have hh : walkPattern (s.1+1) i ≠ walkPattern s.1 i →
      i = walkAxis (s.1+2) := fun h => (walk_pattern_change s.1 i).mp h.symm
  have he : walkPattern (s.1+1) i = walkPattern s.1 i →
      jointNext s i = s.2.1 i := by
    intro h
    have hi : i ≠ walkAxis (s.1+2) := by
      intro hi
      exact ((walk_pattern_change s.1 i).mpr hi) h.symm
    simp only [jointNext, hi, ↓reduceIte]
  unfold walkPicked jointEdges keyEdges
  by_cases h : walkPattern (s.1+1) i = walkPattern s.1 i
  · rw [h, if_pos rfl, he h]
  · rw [if_neg h]

/-- Swap the last two tail coordinates in a physical embedding. -/
def swapEmbedding {p n : ℕ} (E : TailEmbedding p n) : TailEmbedding p n where
  point x a := E.point x (swapLast a)
  inj := by
    intro x y h
    have hh : (x.1, swapLast x.2) = (y.1, swapLast y.2) := E.inj h
    have hinj : Function.Injective swapLast := by
      intro a b he
      have h' : ∀ u : Tail, swapLast (swapLast u) = u := by
        intro u
        funext i
        fin_cases i <;> rfl
      simpa only [h'] using congrArg swapLast he
    have h₁ := congrArg (fun z : Vertex p × Tail => z.1) hh
    have h₂ := congrArg (fun z : Vertex p × Tail => z.2) hh
    exact Prod.ext h₁ (hinj h₂)
  rect := by
    intro a b c d hab hac had hbc hbd hcd hp ht
    let f : Vertex p × Tail → Vertex p × Tail := fun z => (z.1,swapLast z.2)
    have hf : Function.Injective f := by
      intro x y h
      have h' : ∀ u : Tail, swapLast (swapLast u) = u := by
        intro u
        funext i
        fin_cases i <;> rfl
      have hh : (x.1, swapLast x.2) = (y.1, swapLast y.2) := h
      have h₁ := congrArg (fun z : Vertex p × Tail => z.1) hh
      have h₂ := congrArg (fun z : Vertex p × Tail => swapLast z.2) hh
      have h₂' : x.2 = y.2 := by simpa only [h'] using h₂
      exact Prod.ext h₁ h₂'
    have ht' : ∀ i, bitZ ((f a).2 i) + bitZ ((f b).2 i) =
        bitZ ((f c).2 i) + bitZ ((f d).2 i) := by
      intro i
      fin_cases i
      · exact ht 0
      · exact ht 2
      · exact ht 1
    exact E.rect (f a) (f b) (f c) (f d) (hf.ne hab) (hf.ne hac) (hf.ne had)
      (hf.ne hbc) (hf.ne hbd) (hf.ne hcd) hp ht'

theorem swapEmbedding_stable {p n : ℕ} (E : TailEmbedding p n)
    (χ : Vertex n → Vertex n → Bool) (h : E.Stable χ) : (swapEmbedding E).Stable χ := by
  intro x y a b c d hd
  apply h
  funext i
  fin_cases i
  · exact congrFun hd 0
  · exact congrFun hd 2
  · exact congrFun hd 1

/-- The physical four-cube sample is the corresponding normalized edge sample. -/
theorem physical_profile_sample {p l₀ l₁ l₂ : ℕ}
    (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (e : EdgeChoices) (he : ∀ i b, (e i b).1 ≠ (e i b).2) (j : Fin 6) (x y : Vertex p) :
    extractedProfile (walkRecolor χ j)
      ((physicalWalkEmbedding u v w hu hv hw h₀ h₁ h₂ e he j).layer x y) =
      edgeSample (walkColour (crossLabelColour u v w χ x y) e j) := by
  funext i
  simp only [extractedProfile, edgeSample, TailEmbedding.layer, layerPoint, layerVertex_tail]
  rfl

theorem physical_departing_sample {p l₀ l₁ l₂ : ℕ}
    (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (e : EdgeChoices) (he : ∀ i b, (e i b).1 ≠ (e i b).2) (j : Fin 6) (x y : Vertex p) :
    extractedProfile (walkRecolor χ j)
      ((swapEmbedding (physicalWalkEmbedding u v w hu hv hw h₀ h₁ h₂ e he j)).layer x y) =
      edgeSample (departingColour (crossLabelColour u v w χ x y) e j) := by
  funext i
  simp only [extractedProfile, edgeSample, TailEmbedding.layer, layerPoint, layerVertex_tail]
  rfl

theorem physical_joint_shared {p l₀ l₁ l₂ : ℕ}
    (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (ha : ∀ x y, LabelAlignment (crossLabelColour u v w χ x y))
    (s : JointSlot) (x y : Vertex p) :
    SharedFace
      (extractedProfile (walkRecolor χ s.1)
        ((swapEmbedding (physicalWalkEmbedding u v w hu hv hw h₀ h₁ h₂
          (jointEdges s) (jointEdges_distinct s) s.1)).layer x y))
      (extractedProfile (walkRecolor χ (s.1+1))
        ((physicalWalkEmbedding u v w hu hv hw h₀ h₁ h₂
          (jointEdges s) (jointEdges_distinct s) (s.1+1)).layer x y)) := by
  rw [physical_departing_sample, physical_profile_sample]
  exact walk_sharedFace _ (ha x y) _ _

end
end GrahamR
