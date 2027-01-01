import GrahamR.WalkSharedFace
import GrahamR.DimensionSelection
import GrahamR.Singleton

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Read the three selected labels as one point of the physical cube. -/
def labelPoint {p l₀ l₁ l₂ : ℕ} (u : Fin 4 → Vertex l₀)
    (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂) (x : Vertex p)
    (a : Labels) : Vertex (((p+l₀)+l₁)+l₂) :=
  pack u v w (x,a 0,a 1,a 2)

def axisBlock {p : ℕ} (x : Vertex p) (i : Fin 3) (a : Fin 4) : BlockPoint p :=
  let f : Labels := Function.update (fun _ => 0) i a
  (x,f 0,f 1,f 2)

theorem axisBlock_read {p : ℕ} (x : Vertex p) (i : Fin 3) (a : Fin 4) :
    (![ (axisBlock x i a).2.1, (axisBlock x i a).2.2.1,
         (axisBlock x i a).2.2.2 ] : Fin 3 → Fin 4) i = a := by
  fin_cases i <;> simp [axisBlock]

theorem axisBlock_injective {p : ℕ} (x : Vertex p) (i : Fin 3) :
    Function.Injective (axisBlock x i) := by
  intro a b h
  have hh := congrArg (fun t : BlockPoint p =>
    (![t.2.1,t.2.2.1,t.2.2.2] : Fin 3 → Fin 4) i) h
  simpa only [axisBlock_read] using hh

theorem axisBlock_balance {p : ℕ} (x : Vertex p) (i : Fin 3) :
    BlockBalance (axisBlock x i 0) (axisBlock x i 1)
      (axisBlock x i 2) (axisBlock x i 3) := by
  have h : ∀ i : Fin 3,
      QuadBal (Function.update (fun _ => (0 : Fin 4)) i 0 0)
        (Function.update (fun _ => (0 : Fin 4)) i 1 0)
        (Function.update (fun _ => (0 : Fin 4)) i 2 0)
        (Function.update (fun _ => (0 : Fin 4)) i 3 0) ∧
      QuadBal (Function.update (fun _ => (0 : Fin 4)) i 0 1)
        (Function.update (fun _ => (0 : Fin 4)) i 1 1)
        (Function.update (fun _ => (0 : Fin 4)) i 2 1)
        (Function.update (fun _ => (0 : Fin 4)) i 3 1) ∧
      QuadBal (Function.update (fun _ => (0 : Fin 4)) i 0 2)
        (Function.update (fun _ => (0 : Fin 4)) i 1 2)
        (Function.update (fun _ => (0 : Fin 4)) i 2 2)
        (Function.update (fun _ => (0 : Fin 4)) i 3 2) := by decide
  unfold BlockBalance axisBlock
  exact ⟨fun _ => rfl, (h i).1, (h i).2.1, (h i).2.2⟩

theorem labelPoint_axis_rect {p l₀ l₁ l₂ : ℕ} {u : Fin 4 → Vertex l₀}
    {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (x : Vertex p) (i : Fin 3) :
    Rect (labelPoint u v w x (Function.update (fun _ => 0) i 0))
      (labelPoint u v w x (Function.update (fun _ => 0) i 1))
      (labelPoint u v w x (Function.update (fun _ => 0) i 2))
      (labelPoint u v w x (Function.update (fun _ => 0) i 3)) := by
  have hi := axisBlock_injective x i
  unfold labelPoint
  change Rect (pack u v w (axisBlock x i 0)) (pack u v w (axisBlock x i 1))
    (pack u v w (axisBlock x i 2)) (pack u v w (axisBlock x i 3))
  exact pack_rect hu hv hw h₀ h₁ h₂
    (hi.ne (by decide : (0 : Fin 4) ≠ 1)) (hi.ne (by decide : (0 : Fin 4) ≠ 2))
    (hi.ne (by decide : (0 : Fin 4) ≠ 3)) (hi.ne (by decide : (1 : Fin 4) ≠ 2))
    (hi.ne (by decide : (1 : Fin 4) ≠ 3)) (hi.ne (by decide : (2 : Fin 4) ≠ 3))
    (axisBlock_balance x i)

def labelColour {p l₀ l₁ l₂ : ℕ} (u : Fin 4 → Vertex l₀)
    (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (x : Vertex p) : Labels → Labels → Bool :=
  fun a b => χ (labelPoint u v w x a) (labelPoint u v w x b)

theorem labelColour_alignment {p l₀ l₁ l₂ : ℕ}
    (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (x : Vertex p)
    (ha : ∀ x y a₀ b₀ a₁ b₁ a₂ b₂ a₀' b₀' a₁' b₁' a₂' b₂',
      Aligned a₀ b₀ a₀' b₀' → Aligned a₁ b₁ a₁' b₁' → Aligned a₂ b₂ a₂' b₂' →
      χ (pack u v w (x,a₀,a₁,a₂)) (pack u v w (y,b₀,b₁,b₂)) =
      χ (pack u v w (x,a₀',a₁',a₂')) (pack u v w (y,b₀',b₁',b₂'))) :
    LabelAlignment (labelColour u v w χ x) := by
  intro a b c d h
  exact ha x x _ _ _ _ _ _ _ _ _ _ _ _ (h 0) (h 1) (h 2)

theorem labelColour_axis_not_mono {p l₀ l₁ l₂ : ℕ}
    {u : Fin 4 → Vertex l₀} {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (hn : ¬ HasMonoRect χ) (x : Vertex p) (i : Fin 3) :
    ¬ Mono (AxisColour (labelColour u v w χ x) i) 0 1 2 3 := by
  intro hm
  exact hn ⟨_,_,_,_,labelPoint_axis_rect hu hv hw h₀ h₁ h₂ x i,hm⟩

theorem labelColour_edges {p l₀ l₁ l₂ : ℕ}
    {u : Fin 4 → Vertex l₀} {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (hs : SymColor χ) (hn : ¬ HasMonoRect χ) (x : Vertex p) :
    ∃ e : EdgeChoices, (∀ i b, (e i b).1 ≠ (e i b).2) ∧
      ∀ i b, AxisColour (labelColour u v w χ x) i (e i b).1 (e i b).2 = b := by
  have hsym : SymColor (labelColour u v w χ x) := fun a b => hs _ _
  have he (i : Fin 3) (b : Bool) : ∃ a c : Fin 4, a ≠ c ∧
      AxisColour (labelColour u v w χ x) i a c = b :=
    axis_edge_of_colour _ (fun a c => hsym _ _) (labelColour_axis_not_mono
      hu hv hw h₀ h₁ h₂ χ hn x i) b
  choose a c hac hcol using he
  exact ⟨fun i b => (a i b,c i b),hac,hcol⟩

end GrahamR
