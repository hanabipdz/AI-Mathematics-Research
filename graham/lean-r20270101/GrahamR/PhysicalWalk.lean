import GrahamR.PhysicalAxes
import GrahamR.WalkEventCoverage

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def crossLabelColour {p l₀ l₁ l₂ : ℕ} (u : Fin 4 → Vertex l₀)
    (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (x y : Vertex p) : Labels → Labels → Bool :=
  fun a b => χ (labelPoint u v w x a) (labelPoint u v w y b)

/-- The alignment chosen in the physical cube applies to every pair of prefixes. -/
theorem crossLabelColour_alignment {p l₀ l₁ l₂ : ℕ}
    (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (ha : ∀ x y a₀ b₀ a₁ b₁ a₂ b₂ a₀' b₀' a₁' b₁' a₂' b₂',
      Aligned a₀ b₀ a₀' b₀' → Aligned a₁ b₁ a₁' b₁' → Aligned a₂ b₂ a₂' b₂' →
      χ (pack u v w (x,a₀,a₁,a₂)) (pack u v w (y,b₀,b₁,b₂)) =
      χ (pack u v w (x,a₀',a₁',a₂')) (pack u v w (y,b₀',b₁',b₂')))
    (x y : Vertex p) : LabelAlignment (crossLabelColour u v w χ x y) := by
  intro a b c d h
  exact ha x y _ _ _ _ _ _ _ _ _ _ _ _ (h 0) (h 1) (h 2)

/-- Each step uses three actual selected vertices. -/
def walkPhysicalPoint {p l₀ l₁ l₂ : ℕ} (u : Fin 4 → Vertex l₀)
    (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (x : Vertex p) (e : EdgeChoices) (j : Fin 6) (a : Tail) :
    Vertex (((p+l₀)+l₁)+l₂) := labelPoint u v w x (walkPicked e j a)

theorem walkColour_physical {p l₀ l₁ l₂ : ℕ}
    (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (x y : Vertex p) (e : EdgeChoices) (j : Fin 6) (a b : Tail) :
    walkColour (crossLabelColour u v w χ x y) e j a b =
      recolor (decide (j.val % 2 = 1))
        (χ (walkPhysicalPoint u v w x e j a) (walkPhysicalPoint u v w y e j b)) := rfl

/-- At each prefix one can choose the six edges and all six normalized codes
    simultaneously, in the original physical cube. -/
theorem physical_walk_tables {p l₀ l₁ l₂ : ℕ}
    {u : Fin 4 → Vertex l₀} {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (hs : SymColor χ) (hn : ¬ HasMonoRect χ)
    (ha : ∀ x y, LabelAlignment (crossLabelColour u v w χ x y))
    (x : Vertex p) :
    ∃ e : EdgeChoices, (∀ i b, (e i b).1 ≠ (e i b).2) ∧
      (∀ i b, AxisColour (labelColour u v w χ x) i (e i b).1 (e i b).2 = b) ∧
      ∃ g : Fin 6 → ℕ, (∀ j, 1024 ≤ g j ∧ g j < 2048) ∧
        ∀ j a b, a ≠ b →
          recolor (decide (j.val % 2 = 1))
            (χ (walkPhysicalPoint u v w x e j a) (walkPhysicalPoint u v w x e j b)) =
              baseColor (g j) (diff a b) := by
  obtain ⟨e,he,hc⟩ := labelColour_edges hu hv hw h₀ h₁ h₂ χ hs hn x
  have hs' : SymColor (labelColour u v w χ x) := fun a b => hs _ _
  obtain ⟨g,hg,hh⟩ := walk_tables _ hs' (ha x x) e hc
  exact ⟨e,he,hc,g,hg,hh⟩

/-- The two consecutive physical readings share the required face. -/
theorem physical_walk_shared {p l₀ l₁ l₂ : ℕ}
    (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (x y : Vertex p) (ha : LabelAlignment (crossLabelColour u v w χ x y))
    (e : EdgeChoices) (j : Fin 6) :
    SharedFace
      (edgeSample (fun a b => walkColour (crossLabelColour u v w χ x y) e j
        (swapLast a) (swapLast b)))
      (edgeSample (fun a b => walkColour (crossLabelColour u v w χ x y) e (j+1) a b)) :=
  walk_sharedFace _ ha e j

end GrahamR
