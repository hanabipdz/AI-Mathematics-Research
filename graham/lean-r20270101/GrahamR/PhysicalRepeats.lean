import GrahamR.PrefixRepeats

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {p l₀ l₁ l₂ : ℕ}
variable {u : Fin 4 → Vertex l₀} {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
variable (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
variable (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
  (h₁ : Rect (v 0) (v 1) (v 2) (v 3)) (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
variable {χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool}
variable (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
variable (ha : ∀ x y, LabelAlignment (crossLabelColour u v w χ x y))
variable (d : (x : Vertex p) → PrefixData (labelColour u v w χ x))
include hu hv hw h₀ h₁ h₂ hs hn ha

/-- Repeated physical triples give a feasible cross-layer profile. -/
theorem physical_good_of_repeat (x y : Vertex p) (hxy : x ≠ y) (j : Fin 6)
    (heq : (d y).stepLabel j = (d x).stepLabel j) :
    ∃ H : Profile, GoodProfile (1024 + ((d x).code j).val) H := by
  let e := (d x).choices
  have he : ∀ i b, (e i b).1 ≠ (e i b).2 := (d x).choices_distinct
  let E := physicalWalkEmbedding (p := p) u v w hu hv hw h₀ h₁ h₂ e he j
  have hst : E.Stable (walkRecolor χ j) :=
    physicalWalkEmbedding_recolor_stable E χ
      (physicalWalkEmbedding_stable u v w hu hv hw h₀ h₁ h₂ χ ha e he j) j
  have hx : InternalTable E (walkRecolor χ j) x (1024 + ((d x).code j).val) :=
    fun a b hab => (d x).internal j a b hab
  have hept (t : Tail) : E.point y t =
      walkPhysicalPoint u v w y (d y).choices j t := by
    change walkPhysicalPoint u v w y (d x).choices j t = _
    unfold walkPhysicalPoint
    rw [(d x).stepLabel_picked (d y) j heq.symm t]
  have hc : (d y).code j = (d x).code j := (d y).stepLabel_code (d x) j heq
  have hy : InternalTable E (walkRecolor χ j) y (1024 + ((d x).code j).val) := by
    intro a b hab
    change recolor _ (χ (E.point y a) (E.point y b)) = _
    rw [hept a, hept b, ← hc]
    exact (d y).internal j a b hab
  exact ⟨_, E.layer_good_of_tables (walkRecolor χ j) (walkRecolor_sym hs j)
    (walkRecolor_noRect hn j) hst hxy hx hy⟩

/-- Each nonexceptional prefix supplies six cycle nodes with the required
    face identities. -/
theorem physical_cycle_of_nonexceptional (x : Vertex p)
    (hx : exceptionalPrefix (labelColour u v w χ) d x = false) :
    ∃ a : Fin 6 → CycleNode,
      (∀ j, cycleCode (a j) = rawCode (1024 + ((d x).code j).val)) ∧
      ∀ j (i : Fin 2), (cycleSwapRaw (cycleCode (a j))).testBit (faceIndex i).val =
        !((cycleCode (a (j+1))).testBit (faceIndex i).val) := by
  have hh (j : Fin 6) : ∃ a : CycleNode,
      cycleCode a = rawCode (1024 + ((d x).code j).val) := by
    obtain ⟨y,hy,he⟩ := prefix_repeat (labelColour u v w χ) d hx j
    obtain ⟨H,hH⟩ := physical_good_of_repeat hu hv hw h₀ h₁ h₂ hs hn ha d x y
      (Ne.symm hy) j he
    have hg : 1024 ≤ 1024 + ((d x).code j).val := by omega
    have hg' : 1024 + ((d x).code j).val < 2048 := by have := ((d x).code j).isLt; omega
    obtain ⟨a,ha'⟩ := cycle_of_good hg hg' hH
    exact ⟨a,ha'⟩
  choose a ha' using hh
  refine ⟨a,ha',?_⟩
  intro j i
  rw [ha' j, ha' (j+1)]
  have hg (k : Fin 6) : 1024 ≤ 1024 + ((d x).code k).val := by omega
  have hg' (k : Fin 6) : 1024 + ((d x).code k).val < 2048 := by
    have := ((d x).code k).isLt
    omega
  exact face_bits_opposite (labelColour u v w χ x) (ha x x) (d x).choices j _ _
    (hg j) (hg (j+1)) (hg' j) (hg' (j+1))
    ((d x).internal j) ((d x).internal (j+1)) i

end
end
end GrahamR
