import GrahamR.PhysicalSlotCover

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The physical edges of a slot, used independently of the colouring. -/
def keyEdges (k : PhysicalTriple) : EdgeChoices := fun i _ => (edgeNumber.symm (k i)).val

theorem keyEdges_distinct (k : PhysicalTriple) (i : Fin 3) (b : Bool) :
    (keyEdges k i b).1 ≠ (keyEdges k i b).2 :=
  ne_of_lt (edgeNumber.symm (k i)).property

theorem keyEdges_picked {col : Fin 3 → Fin 6 → Bool} (hc : BothColours col)
    (j : Fin 6) (t : Triple col j) (a : Tail) :
    walkPicked (keyEdges (tripleKey t)) j a = walkPicked (tripleEdges hc j t) j a := by
  funext i
  simp only [walkPicked, keyEdges, tripleKey, tripleEdges, ↓reduceIte]

theorem rawCode_injective {g h : ℕ} (hg : 1024 ≤ g) (hh : 1024 ≤ h)
    (he : rawCode g = rawCode h) : g = h := by
  unfold rawCode at he
  omega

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

/-- Matching a slot fixes the internal table of its actual physical embedding. -/
theorem physical_slot_internal (x : Vertex p) (j : Fin 6) (k : PhysicalTriple) (g : ℕ)
    (hg : 1024 ≤ g)
    (hm : MatchesSlot (physicalSlotCode hu hv hw h₀ h₁ h₂ hs hn x) j k (rawCode g)) :
    ∀ a b : Tail, a ≠ b →
      walkRecolor χ j
        ((physicalWalkEmbedding u v w hu hv hw h₀ h₁ h₂ (keyEdges k) (keyEdges_distinct k) j).point x a)
        ((physicalWalkEmbedding u v w hu hv hw h₀ h₁ h₂ (keyEdges k) (keyEdges_distinct k) j).point x b) =
      baseColor g (diff a b) := by
  obtain ⟨t,ht,hc⟩ := hm
  subst k
  have he : 1024 + (atlasCode _ (physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn x) j t).val = g := by
    apply rawCode_injective (by omega) hg
    exact hc
  intro a b hab
  have hh := atlasCode_internal (labelColour u v w χ x) (fun a b => hs _ _) (ha x x)
    (physicalAtlasBoth hu hv hw h₀ h₁ h₂ hs hn x) j t a b hab
  rw [he] at hh
  change recolor _ (χ (labelPoint u v w x (walkPicked (keyEdges (tripleKey t)) j a))
    (labelPoint u v w x (walkPicked (keyEdges (tripleKey t)) j b))) = _
  rw [keyEdges_picked, keyEdges_picked]
  exact hh

end
end
end GrahamR
