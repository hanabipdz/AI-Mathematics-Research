import GrahamR.TableSelection

namespace GrahamR
set_option maxHeartbeats 4000000

abbrev ColoringX (X : Type*) (j L : ℕ) :=
  X → (Fin j → Fin 4) → Vertex L → X → (Fin j → Fin 4) → Vertex L → Bool

def ColorSymX {X : Type*} {j L : ℕ} (χ : ColoringX X j L) : Prop :=
  ∀ x a z y b w, χ x a z y b w = χ y b w x a z

def StableAtX {X : Type*} {j L : ℕ} (χ : ColoringX X j L) : Prop :=
  ∀ x y z a b a' b', (∀ i, Aligned (a i) (b i) (a' i) (b' i)) →
    χ x a z y b z = χ x a' z y b' z

theorem select_fourX {X : Type*} [Fintype X] {j L : ℕ}
    (hL : 3 * tableBits j (Fintype.card X) + 2 ≤ L)
    (χ : ColoringX X j L) (hs : ColorSymX χ) (ha : StableAtX χ) :
    ∃ w : Fin 4 → Vertex L, Function.Injective w ∧ Rect (w 0) (w 1) (w 2) (w 3) ∧
      ∀ x y a b u v, χ x a (w u) y b (w u) = χ x a (w v) y b (w v) := by
  classical
  let e := Fintype.equivFin X
  let ψ : Coloring (Fintype.card X) j L :=
    fun x a z y b w => χ (e.symm x) a z (e.symm y) b w
  have hs' : ColorSym ψ := fun x a z y b w => hs _ _ _ _ _ _
  have ha' : StableAt ψ := fun x y z a b a' b' h => ha _ _ _ _ _ _ _ h
  obtain ⟨w,hi,hr,hw⟩ := select_four hL ψ hs' ha'
  refine ⟨w,hi,hr,?_⟩
  intro x y a b u v
  simpa only [ψ, Equiv.symm_apply_apply] using hw (e x) (e y) a b u v

theorem aligned_switch {α β : Type*} {a b a' b' : α}
    (h : Aligned a b a' b') (f : α → α → β)
    (hf : ∀ u v, f u u = f v v) : f a b = f a' b' := by
  rcases h with ⟨hab,hab'⟩ | ⟨ha,hb⟩
  · subst b; subst b'; exact hf _ _
  · subst a'; subst b'; rfl

abbrev Color3 (X : Type*) (l₀ l₁ l₂ : ℕ) :=
  X → Vertex l₀ → Vertex l₁ → Vertex l₂ →
    X → Vertex l₀ → Vertex l₁ → Vertex l₂ → Bool

def Sym3 {X : Type*} {l₀ l₁ l₂ : ℕ} (χ : Color3 X l₀ l₁ l₂) : Prop :=
  ∀ x a b c y a' b' c', χ x a b c y a' b' c' = χ y a' b' c' x a b c

/-- Three stable rectangular blocks, selected from the last block backwards.
    The prefix type may be any finite type. -/
theorem select_three {X : Type*} [Fintype X] {l₀ l₁ l₂ : ℕ}
    (χ : Color3 X l₀ l₁ l₂) (hs : Sym3 χ)
    (h₀ : 3 * tableBits 2 (Fintype.card X) + 2 ≤ l₀)
    (h₁ : 3 * tableBits 1 (Fintype.card (X × Vertex l₀)) + 2 ≤ l₁)
    (h₂ : 3 * tableBits 0 (Fintype.card (X × Vertex l₀ × Vertex l₁)) + 2 ≤ l₂) :
    ∃ u : Fin 4 → Vertex l₀, ∃ v : Fin 4 → Vertex l₁, ∃ w : Fin 4 → Vertex l₂,
      Function.Injective u ∧ Function.Injective v ∧ Function.Injective w ∧
      Rect (u 0) (u 1) (u 2) (u 3) ∧ Rect (v 0) (v 1) (v 2) (v 3) ∧
      Rect (w 0) (w 1) (w 2) (w 3) ∧
      ∀ x y a₀ b₀ a₁ b₁ a₂ b₂ a₀' b₀' a₁' b₁' a₂' b₂',
        Aligned a₀ b₀ a₀' b₀' → Aligned a₁ b₁ a₁' b₁' →
        Aligned a₂ b₂ a₂' b₂' →
        χ x (u a₀) (v a₁) (w a₂) y (u b₀) (v b₁) (w b₂) =
        χ x (u a₀') (v a₁') (w a₂') y (u b₀') (v b₁') (w b₂') := by
  classical
  let χ₂ : ColoringX (X × Vertex l₀ × Vertex l₁) 0 l₂ :=
    fun x _ z y _ z' => χ x.1 x.2.1 x.2.2 z y.1 y.2.1 y.2.2 z'
  have hs₂ : ColorSymX χ₂ := fun x a z y b z' => hs _ _ _ _ _ _ _ _
  have ha₂ : StableAtX χ₂ := by intro x y z a b a' b' h; rfl
  obtain ⟨w,hw,hrw,sw⟩ := select_fourX h₂ χ₂ hs₂ ha₂
  have sw' (x y : X) (a a' : Vertex l₀) (b b' : Vertex l₁) (i j : Fin 4) :
      χ x a b (w i) y a' b' (w i) = χ x a b (w j) y a' b' (w j) :=
    sw (x,a,b) (y,a',b') (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) i j
  let χ₁ : ColoringX (X × Vertex l₀) 1 l₁ :=
    fun x a z y b z' => χ x.1 x.2 z (w (a 0)) y.1 y.2 z' (w (b 0))
  have hs₁ : ColorSymX χ₁ := fun x a z y b z' => hs _ _ _ _ _ _ _ _
  have ha₁ : StableAtX χ₁ := by
    intro x y z a b a' b' h
    exact aligned_switch (h 0)
      (fun i j => χ x.1 x.2 z (w i) y.1 y.2 z (w j))
      (fun i j => sw' x.1 y.1 x.2 y.2 z z i j)
  obtain ⟨v,hv,hrv,sv⟩ := select_fourX h₁ χ₁ hs₁ ha₁
  have sv' (x y : X) (a a' : Vertex l₀) (i j k k' : Fin 4) :
      χ x a (v k) (w i) y a' (v k) (w j) =
        χ x a (v k') (w i) y a' (v k') (w j) :=
    sv (x,a) (y,a') (fun _ => i) (fun _ => j) k k'
  let χ₀ : ColoringX X 2 l₀ :=
    fun x a z y b z' => χ x z (v (a 0)) (w (a 1)) y z' (v (b 0)) (w (b 1))
  have hs₀ : ColorSymX χ₀ := fun x a z y b z' => hs _ _ _ _ _ _ _ _
  have ha₀ : StableAtX χ₀ := by
    intro x y z a b a' b' h
    change χ x z (v (a 0)) (w (a 1)) y z (v (b 0)) (w (b 1)) =
      χ x z (v (a' 0)) (w (a' 1)) y z (v (b' 0)) (w (b' 1))
    calc
      _ = χ x z (v (a' 0)) (w (a 1)) y z (v (b' 0)) (w (b 1)) :=
        aligned_switch (h 0)
          (fun i j => χ x z (v i) (w (a 1)) y z (v j) (w (b 1)))
          (fun i j => sv' x y z z (a 1) (b 1) i j)
      _ = _ := aligned_switch (h 1)
          (fun i j => χ x z (v (a' 0)) (w i) y z (v (b' 0)) (w j))
          (fun i j => sw' x y z z (v (a' 0)) (v (b' 0)) i j)
  obtain ⟨u,hu,hru,su⟩ := select_fourX h₀ χ₀ hs₀ ha₀
  have su' (x y : X) (a a' b b' : Fin 4) (i j : Fin 4) :
      χ x (u i) (v a) (w b) y (u i) (v a') (w b') =
        χ x (u j) (v a) (w b) y (u j) (v a') (w b') := by
    let A : Fin 2 → Fin 4 := ![a,b]
    let B : Fin 2 → Fin 4 := ![a',b']
    exact su x y A B i j
  refine ⟨u,v,w,hu,hv,hw,hru,hrv,hrw,?_⟩
  intro x y a₀ b₀ a₁ b₁ a₂ b₂ a₀' b₀' a₁' b₁' a₂' b₂' h0 h1 h2
  calc
    _ = χ x (u a₀') (v a₁) (w a₂) y (u b₀') (v b₁) (w b₂) :=
      aligned_switch h0
        (fun i j => χ x (u i) (v a₁) (w a₂) y (u j) (v b₁) (w b₂))
        (fun i j => su' x y a₁ b₁ a₂ b₂ i j)
    _ = χ x (u a₀') (v a₁') (w a₂) y (u b₀') (v b₁') (w b₂) :=
      aligned_switch h1
        (fun i j => χ x (u a₀') (v i) (w a₂) y (u b₀') (v j) (w b₂))
        (fun i j => sv' x y (u a₀') (u b₀') a₂ b₂ i j)
    _ = _ := aligned_switch h2
      (fun i j => χ x (u a₀') (v a₁') (w i) y (u b₀') (v b₁') (w j))
      (fun i j => sw' x y (u a₀') (u b₀') (v a₁') (v b₁') i j)

end GrahamR
