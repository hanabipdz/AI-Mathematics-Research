import GrahamR.StableBlocks
import Mathlib.Data.Fin.VecNotation

namespace GrahamR
set_option maxHeartbeats 8000000

def quadBits : Fin 4 → Fin 2 → Bool :=
  ![![false,false], ![true,true], ![false,true], ![true,false]]

def QuadBal (a b c d : Fin 4) : Prop :=
  ∀ i, bitZ (quadBits a i) + bitZ (quadBits b i) =
    bitZ (quadBits c i) + bitZ (quadBits d i)

instance (a b c d : Fin 4) : Decidable (QuadBal a b c d) := by
  unfold QuadBal
  infer_instance

/-- Any bit coordinate of a physical rectangle respects the abstract square. -/
theorem quad_preserves_bits :
    ∀ a b c d : Fin 4, ∀ g : Fin 4 → Bool,
      bitZ (g 0) + bitZ (g 1) = bitZ (g 2) + bitZ (g 3) →
      QuadBal a b c d → bitZ (g a) + bitZ (g b) = bitZ (g c) + bitZ (g d) := by
  decide

def Balance {n : ℕ} (a b c d : Vertex n) : Prop :=
  ∀ i, bitZ (a i) + bitZ (b i) = bitZ (c i) + bitZ (d i)

theorem quad_preserves {n : ℕ} (u : Fin 4 → Vertex n)
    (hr : Rect (u 0) (u 1) (u 2) (u 3)) {a b c d : Fin 4}
    (h : QuadBal a b c d) : Balance (u a) (u b) (u c) (u d) := by
  intro i
  exact quad_preserves_bits a b c d (fun k => u k i) (hr.2.2.2.2.2.2 i) h

theorem join_balance {m n : ℕ}
    {a b c d : Vertex m} {e f g h : Vertex n}
    (h₁ : Balance a b c d) (h₂ : Balance e f g h) :
    Balance (joinWords a e) (joinWords b f) (joinWords c g) (joinWords d h) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [joinWords, Fin.append_left] using h₁ j
  · intro j
    simpa only [joinWords, Fin.append_right] using h₂ j

abbrev BlockPoint (p : ℕ) := Vertex p × Fin 4 × Fin 4 × Fin 4

def pack {p l₀ l₁ l₂ : ℕ} (u : Fin 4 → Vertex l₀)
    (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (x : BlockPoint p) : Vertex (((p+l₀)+l₁)+l₂) :=
  joinWords (joinWords (joinWords x.1 (u x.2.1)) (v x.2.2.1)) (w x.2.2.2)

theorem pack_injective {p l₀ l₁ l₂ : ℕ} {u : Fin 4 → Vertex l₀}
    {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w) :
    Function.Injective (pack (p := p) u v w) := by
  intro x y h
  obtain ⟨h,h₃⟩ := joinWords_inj h
  obtain ⟨h,h₂⟩ := joinWords_inj h
  obtain ⟨h,h₁⟩ := joinWords_inj h
  exact Prod.ext h (Prod.ext (hu h₁) (Prod.ext (hv h₂) (hw h₃)))

def BlockBalance {p : ℕ} (a b c d : BlockPoint p) : Prop :=
  Balance a.1 b.1 c.1 d.1 ∧ QuadBal a.2.1 b.2.1 c.2.1 d.2.1 ∧
    QuadBal a.2.2.1 b.2.2.1 c.2.2.1 d.2.2.1 ∧
    QuadBal a.2.2.2 b.2.2.2 c.2.2.2 d.2.2.2

theorem pack_balance {p l₀ l₁ l₂ : ℕ} {u : Fin 4 → Vertex l₀}
    {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    {a b c d : BlockPoint p} (h : BlockBalance a b c d) :
    Balance (pack u v w a) (pack u v w b) (pack u v w c) (pack u v w d) :=
  join_balance (join_balance (join_balance h.1 (quad_preserves u h₀ h.2.1))
    (quad_preserves v h₁ h.2.2.1)) (quad_preserves w h₂ h.2.2.2)

theorem pack_rect {p l₀ l₁ l₂ : ℕ} {u : Fin 4 → Vertex l₀}
    {v : Fin 4 → Vertex l₁} {w : Fin 4 → Vertex l₂}
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    {a b c d : BlockPoint p} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (h : BlockBalance a b c d) :
    Rect (pack u v w a) (pack u v w b) (pack u v w c) (pack u v w d) := by
  have hi := pack_injective (p := p) hu hv hw
  exact ⟨hi.ne hab, hi.ne hac, hi.ne had, hi.ne hbc, hi.ne hbd, hi.ne hcd,
    pack_balance h₀ h₁ h₂ h⟩

/-- Selection in the actual binary cube, including preservation of rectangles
    on the reduced product. This is independent of the finite profile argument. -/
theorem select_packed {p l₀ l₁ l₂ : ℕ}
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (hs : SymColor χ)
    (h₀ : 3 * tableBits 2 (2^p) + 2 ≤ l₀)
    (h₁ : 3 * tableBits 1 (2^(p+l₀)) + 2 ≤ l₁)
    (h₂ : 3 * tableBits 0 (2^((p+l₀)+l₁)) + 2 ≤ l₂) :
    ∃ u : Fin 4 → Vertex l₀, ∃ v : Fin 4 → Vertex l₁, ∃ w : Fin 4 → Vertex l₂,
      Function.Injective u ∧ Function.Injective v ∧ Function.Injective w ∧
      Rect (u 0) (u 1) (u 2) (u 3) ∧ Rect (v 0) (v 1) (v 2) (v 3) ∧
      Rect (w 0) (w 1) (w 2) (w 3) ∧
      ∀ x y a₀ b₀ a₁ b₁ a₂ b₂ a₀' b₀' a₁' b₁' a₂' b₂',
        Aligned a₀ b₀ a₀' b₀' → Aligned a₁ b₁ a₁' b₁' → Aligned a₂ b₂ a₂' b₂' →
        χ (pack u v w (x,a₀,a₁,a₂)) (pack u v w (y,b₀,b₁,b₂)) =
        χ (pack u v w (x,a₀',a₁',a₂')) (pack u v w (y,b₀',b₁',b₂')) := by
  classical
  have hc (n : ℕ) : Fintype.card (Vertex n) = 2^n := by simp [Vertex]
  let f : Color3 (Vertex p) l₀ l₁ l₂ :=
    fun x a b c y a' b' c' => χ
      (joinWords (joinWords (joinWords x a) b) c)
      (joinWords (joinWords (joinWords y a') b') c')
  have hf : Sym3 f := fun x a b c y a' b' c' => hs _ _
  have hh₁ : Fintype.card (Vertex p × Vertex l₀) = 2^(p+l₀) := by
    rw [Fintype.card_prod, hc, hc, pow_add]
  have hh₂ : Fintype.card (Vertex p × Vertex l₀ × Vertex l₁) =
      2^((p+l₀)+l₁) := by
    rw [Fintype.card_prod, Fintype.card_prod, hc, hc, hc, pow_add, pow_add]
    ring
  obtain ⟨u,v,w,hu,hv,hw,hr₀,hr₁,hr₂,ha⟩ :=
    select_three f hf (by simpa only [hc] using h₀)
      (by simpa only [hh₁] using h₁) (by simpa only [hh₂] using h₂)
  exact ⟨u,v,w,hu,hv,hw,hr₀,hr₁,hr₂,ha⟩

end GrahamR
