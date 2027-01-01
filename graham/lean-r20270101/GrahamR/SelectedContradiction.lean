import GrahamR.PhysicalWalk
import GrahamR.Blocks
import GrahamR.Tower

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A contradiction for each aligned selected cube suffices for the dimension. -/
theorem forces_of_selected (p : ℕ)
    (h : ∀ {l₀ l₁ l₂ : ℕ} (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁)
      (w : Fin 4 → Vertex l₂)
      (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool),
      SymColor χ → ¬ HasMonoRect χ →
      (∀ x y, LabelAlignment (crossLabelColour u v w χ x y)) →
      Function.Injective u → Function.Injective v → Function.Injective w →
      Rect (u 0) (u 1) (u 2) (u 3) → Rect (v 0) (v 1) (v 2) (v 3) →
      Rect (w 0) (w 1) (w 2) (w 3) → False) :
    Forces (dimension p) := by
  classical
  intro χ hs
  apply (monoPlane_iff_monoRect hs).mpr
  by_contra hn
  have h₀ : 3 * tableBits 2 (2^p) + 2 ≤ blockLen 2 p := le_rfl
  have h₁ : 3 * tableBits 1 (2^(p + blockLen 2 p)) + 2 ≤
      blockLen 1 (firstDim p) := le_rfl
  have h₂ : 3 * tableBits 0 (2^((p + blockLen 2 p) + blockLen 1 (firstDim p))) + 2 ≤
      blockLen 0 (secondDim p) := le_rfl
  obtain ⟨u,v,w,hu,hv,hw,hr₀,hr₁,hr₂,ha⟩ :=
    select_packed (p := p) (l₀ := blockLen 2 p) (l₁ := blockLen 1 (firstDim p))
      (l₂ := blockLen 0 (secondDim p)) χ hs h₀ h₁ h₂
  exact h u v w χ hs hn (crossLabelColour_alignment u v w χ ha) hu hv hw hr₀ hr₁ hr₂

end GrahamR
