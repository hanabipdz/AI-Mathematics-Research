import GrahamR.AtlasRepeats

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem tripleEdges_distinct {col : Fin 3 → Fin 6 → Bool} (hc : BothColours col)
    (j : Fin 6) (t : Triple col j) (i : Fin 3) (b : Bool) :
    (tripleEdges hc j t i b).1 ≠ (tripleEdges hc j t i b).2 :=
  ne_of_lt (edgeNumber.symm (if b = walkPattern j i then (t i).val else (hc i b).choose)).property

theorem tripleEdges_picked_eq {col col' : Fin 3 → Fin 6 → Bool}
    (hc : BothColours col) (hc' : BothColours col') (j : Fin 6)
    (t : Triple col j) (s : Triple col' j) (h : ∀ i, (s i).val = (t i).val)
    (a : Tail) : walkPicked (tripleEdges hc' j s) j a = walkPicked (tripleEdges hc j t) j a := by
  funext i
  simp only [walkPicked, tripleEdges_pattern, h]

section
variable {p l₀ l₁ l₂ : ℕ}
variable {u : Fin 4 → Vertex l₀} {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
variable (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
variable (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
  (h₁ : Rect (v 0) (v 1) (v 2) (v 3)) (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
variable {χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool}
variable (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
variable (ha : ∀ x y, LabelAlignment (crossLabelColour u v w χ x y))

include hu hv hw h₀ h₁ h₂ hs hn ha

def physicalAtlasBoth (x : Vertex p) : BothColours (physicalAxisColours (labelColour u v w χ x)) :=
  physicalAxisColours_both _ (fun a b => hs _ _)
    (labelColour_axis_not_mono hu hv hw h₀ h₁ h₂ χ hn x)

/-- Every repeated physical triple has a feasible profile in its own
    normalized coordinates. -/
theorem atlas_physical_good (x y : Vertex p) (hxy : x ≠ y) (j : Fin 6)
    (t : Triple (physicalAxisColours (labelColour u v w χ x)) j)
    (s : Triple (physicalAxisColours (labelColour u v w χ y)) j)
    (ht : ∀ i, (s i).val = (t i).val)
    (hc : atlasCode _ (physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn x) j t =
      atlasCode _ (physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn y) j s) :
    ∃ H : Profile, GoodProfile
      (1024 + (atlasCode _ (physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn x) j t).val) H := by
  let bx := physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn x
  let by' := physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn y
  let e := tripleEdges bx j t
  have he := tripleEdges_distinct bx j t
  let E := physicalWalkEmbedding (p := p) u v w hu hv hw h₀ h₁ h₂ e he j
  have hst : E.Stable (walkRecolor χ j) :=
    physicalWalkEmbedding_recolor_stable E χ
      (physicalWalkEmbedding_stable u v w hu hv hw h₀ h₁ h₂ χ ha e he j) j
  have hx : InternalTable E (walkRecolor χ j) x (1024 + (atlasCode _ bx j t).val) :=
    fun a b hab => atlasCode_internal _ (fun a b => hs _ _) (ha x x) bx j t a b hab
  have hept (a : Tail) : E.point y a =
      labelPoint u v w y (walkPicked (tripleEdges by' j s) j a) := by
    change labelPoint u v w y (walkPicked (tripleEdges bx j t) j a) = _
    rw [tripleEdges_picked_eq bx by' j t s ht a]
  have hy : InternalTable E (walkRecolor χ j) y (1024 + (atlasCode _ bx j t).val) := by
    intro a b hab
    change recolor _ (χ (E.point y a) (E.point y b)) = _
    rw [hept a, hept b, hc]
    exact atlasCode_internal _ (fun a b => hs _ _) (ha y y) by' j s a b hab
  exact ⟨_, E.layer_good_of_tables (walkRecolor χ j) (walkRecolor_sym hs j)
    (walkRecolor_noRect hn j) hst hxy hx hy⟩

/-- At a nonexceptional prefix all physical triples, simultaneously,
    admit consistent cycle nodes. -/
theorem physical_atlas_cycle (x : Vertex p)
    (hx : atlasExceptional (fun x => labelColour u v w χ x)
      (physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn) x = false) :
    ∃ a : (j : Fin 6) → Triple (physicalAxisColours (labelColour u v w χ x)) j → CycleNode,
      (∀ j t, cycleCode (a j t) = rawCode
        (1024 + (atlasCode _ (physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn x) j t).val)) ∧
      ∀ q : Choices (physicalAxisColours (labelColour u v w χ x)), ∀ j (i : Fin 2),
        (cycleSwapRaw (cycleCode (a j ((choiceSplit _ j) q).1))).testBit (faceIndex i).val =
          !((cycleCode (a (j+1) ((choiceSplit _ (j+1)) q).1)).testBit (faceIndex i).val) := by
  let F := fun x => labelColour u v w χ x
  let hc := physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn
  have hh (j : Fin 6) (t : Triple (physicalAxisColours (F x)) j) :
      ∃ a : CycleNode, cycleCode a = rawCode (1024 + (atlasCode _ (hc x) j t).val) := by
    obtain ⟨y,hy,s,ht,hc'⟩ := atlas_repeat F hc hx j t
    obtain ⟨H,hH⟩ := atlas_physical_good hu hv hw h₀ h₁ h₂ hs hn ha x y
      (Ne.symm hy) j t s ht hc'.symm
    have hg : 1024 ≤ 1024 + (atlasCode _ (hc x) j t).val := by omega
    have hg' : 1024 + (atlasCode _ (hc x) j t).val < 2048 := by
      have := (atlasCode _ (hc x) j t).isLt
      omega
    exact cycle_of_good hg hg' hH
  choose a ha' using hh
  refine ⟨a,ha',?_⟩
  intro q j i
  rw [ha' j, ha' (j+1)]
  exact atlas_face _ (fun a b => hs _ _) (ha x x) (hc x) q j i

end
end
end GrahamR
