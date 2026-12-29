import Graham.StableTables

noncomputable section
namespace Graham

def Aligned {α : Type*} (a b a' b' : α) : Prop :=
  (a = b ∧ a' = b') ∨ (a = a' ∧ b = b')

theorem aligned_switch {α β : Type*} {a b a' b' : α} (h : Aligned a b a' b')
    (f : α → α → β) (hf : f a a = f a' a') :
    f a b = f a' b' := by
  rcases h with ⟨hab,hab'⟩ | ⟨ha,hb⟩
  · subst b; subst b'; exact hf
  · subst a'; subst b'; rfl

abbrev BlockPoint (X : Type*) (l₀ l₁ l₂ : ℕ) :=
  X × Vertex l₀ × Vertex l₁ × Vertex l₂

/-- Select the last block first. Each table records unordered pairs of
    earlier points, so only the number of such pairs enters the length. -/
theorem three_block_selection {X : Type*} [Fintype X] {l₀ l₁ l₂ : ℕ}
    (χ : BlockPoint X l₀ l₁ l₂ → BlockPoint X l₀ l₁ l₂ → Bool)
    (hs : SymColor χ) (hd : ∀ z, χ z z = false)
    (h₀ : (Fintype.card (X × Fin 4 × Fin 4)).choose 2 < l₀)
    (h₁ : 4 * ((Fintype.card (X × Vertex l₀ × Fin 4)).choose 2) + 4 ≤ l₁)
    (h₂ : 4 * ((Fintype.card (X × Vertex l₀ × Vertex l₁)).choose 2) + 4 ≤ l₂) :
    ∃ u : Fin 2 → Vertex l₀, ∃ v : Fin 4 → Vertex l₁, ∃ w : Fin 4 → Vertex l₂,
      Function.Injective u ∧ Function.Injective v ∧ Function.Injective w ∧
      Rect (v 0) (v 1) (v 2) (v 3) ∧ Rect (w 0) (w 1) (w 2) (w 3) ∧
      ∀ (x y : X) (a a' : Fin 2) (b b' c c' : Fin 4)
        (A A' : Fin 2) (B B' C C' : Fin 4),
        Aligned a A a' A' → Aligned b B b' B' → Aligned c C c' C' →
        χ (x,u a,v b,w c) (y,u A,v B,w C) =
          χ (x,u a',v b',w c') (y,u A',v B',w C') := by
  classical
  let F₂ (i : X × Vertex l₀ × Vertex l₁) (u : Vertex l₂)
      (j : X × Vertex l₀ × Vertex l₁) (v : Vertex l₂) :=
    χ (i.1,i.2.1,i.2.2,u) (j.1,j.2.1,j.2.2,v)
  obtain ⟨w,hw,hrw,hw'⟩ := select_table_four (F := F₂)
    (fun i u j v => hs _ _) (fun i u => hd _) h₂
  let F₁ (i : X × Vertex l₀ × Fin 4) (u : Vertex l₁)
      (j : X × Vertex l₀ × Fin 4) (v : Vertex l₁) :=
    χ (i.1,i.2.1,u,w i.2.2) (j.1,j.2.1,v,w j.2.2)
  obtain ⟨v,hv,hrv,hv'⟩ := select_table_four (F := F₁)
    (fun i u j v => hs _ _) (fun i u => hd _) h₁
  let F₀ (i : X × Fin 4 × Fin 4) (u : Vertex l₀)
      (j : X × Fin 4 × Fin 4) (z : Vertex l₀) :=
    χ (i.1,u,v i.2.1,w i.2.2) (j.1,z,v j.2.1,w j.2.2)
  obtain ⟨u₀,u₁,hu,hu'⟩ := select_table_pair (F := F₀)
    (fun i u j v => hs _ _) (fun i u => hd _) h₀
  let u : Fin 2 → Vertex l₀ := ![u₀,u₁]
  have hui : Function.Injective u := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [u] at he ⊢
    · exact (hu he).elim
    · exact (hu he.symm).elim
  have hut (a b : Fin 2) : BlockTablesAgree F₀ (u a) (u b) := by
    fin_cases a <;> fin_cases b
    · intro i j; rfl
    · exact hu'
    · intro i j; exact (hu' i j).symm
    · intro i j; rfl
  refine ⟨u,v,w,hui,hv,hw,hrv,hrw,?_⟩
  intro x y a a' b b' c c' A A' B B' C D ha hb hc
  have step₀ (a₁ a₂ A₁ A₂ : Fin 2) (b₁ B₁ c₁ C₁ : Fin 4)
      (h : Aligned a₁ A₁ a₂ A₂) :
      χ (x,u a₁,v b₁,w c₁) (y,u A₁,v B₁,w C₁) =
        χ (x,u a₂,v b₁,w c₁) (y,u A₂,v B₁,w C₁) := by
    apply aligned_switch h (fun i j => χ (x,u i,v b₁,w c₁) (y,u j,v B₁,w C₁))
    exact hut a₁ a₂ (x,b₁,c₁) (y,B₁,C₁)
  have step₁ (a₁ A₁ : Fin 2) (b₁ b₂ B₁ B₂ c₁ C₁ : Fin 4)
      (h : Aligned b₁ B₁ b₂ B₂) :
      χ (x,u a₁,v b₁,w c₁) (y,u A₁,v B₁,w C₁) =
        χ (x,u a₁,v b₂,w c₁) (y,u A₁,v B₂,w C₁) := by
    apply aligned_switch h (fun i j => χ (x,u a₁,v i,w c₁) (y,u A₁,v j,w C₁))
    exact hv' b₁ b₂ (x,u a₁,c₁) (y,u A₁,C₁)
  have step₂ (a₁ A₁ : Fin 2) (b₁ B₁ c₁ c₂ C₁ C₂ : Fin 4)
      (h : Aligned c₁ C₁ c₂ C₂) :
      χ (x,u a₁,v b₁,w c₁) (y,u A₁,v B₁,w C₁) =
        χ (x,u a₁,v b₁,w c₂) (y,u A₁,v B₁,w C₂) := by
    apply aligned_switch h (fun i j => χ (x,u a₁,v b₁,w i) (y,u A₁,v B₁,w j))
    exact hw' c₁ c₂ (x,u a₁,v b₁) (y,u A₁,v B₁)
  exact (step₀ a a' A A' b B c C ha).trans
    ((step₁ a' A' b b' B B' c C hb).trans (step₂ a' A' b' B' c c' C D hc))

end Graham
