import GrahamR.Extraction
import GrahamR.Tower

namespace GrahamR
set_option maxHeartbeats 8000000

/-- The three selected physical rectangles work simultaneously for every
    injective choice of one edge on each rectangle. -/
theorem dimension_selection (p : ℕ)
    (χ : Vertex (dimension p) → Vertex (dimension p) → Bool)
    (hs : SymColor χ) :
    ∃ u : Fin 4 → Vertex (blockLen 2 p),
    ∃ v : Fin 4 → Vertex (blockLen 1 (firstDim p)),
    ∃ w : Fin 4 → Vertex (blockLen 0 (secondDim p)),
      ∃ hu : Function.Injective u, ∃ hv : Function.Injective v,
      ∃ hw : Function.Injective w,
      ∃ h₀ : Rect (u 0) (u 1) (u 2) (u 3),
      ∃ h₁ : Rect (v 0) (v 1) (v 2) (v 3),
      ∃ h₂ : Rect (w 0) (w 1) (w 2) (w 3),
        ∀ (q : TailPick) (hq : ∀ i, Function.Injective (q i)),
          (selectedEmbedding u v w hu hv hw h₀ h₁ h₂ q hq).Stable χ := by
  have h₀ : 3 * tableBits 2 (2^p) + 2 ≤ blockLen 2 p := le_rfl
  have h₁ : 3 * tableBits 1 (2^(p + blockLen 2 p)) + 2 ≤
      blockLen 1 (firstDim p) := le_rfl
  have h₂ : 3 * tableBits 0 (2^((p + blockLen 2 p) + blockLen 1 (firstDim p))) + 2 ≤
      blockLen 0 (secondDim p) := le_rfl
  obtain ⟨u,v,w,hu,hv,hw,hr₀,hr₁,hr₂,ht⟩ :=
    select_packed (p := p) (l₀ := blockLen 2 p)
      (l₁ := blockLen 1 (firstDim p)) (l₂ := blockLen 0 (secondDim p))
      χ hs h₀ h₁ h₂
  exact ⟨u,v,w,hu,hv,hw,hr₀,hr₁,hr₂,
    fun q hq => selectedEmbedding_stable χ u v w hu hv hw hr₀ hr₁ hr₂ ht q hq⟩

end GrahamR
