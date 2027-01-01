import GrahamR.PhysicalWalk

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def walkTail (j : Fin 6) (t : Tail) : Tail := fun i => t (walkLocal j i)

theorem walkTail_injective (j : Fin 6) : Function.Injective (walkTail j) := by
  intro a b h
  funext i
  have hh := congrFun h (walkOrder j i)
  simpa only [walkTail, walkLocal_order] using hh

def walkPick (e : EdgeChoices) (j : Fin 6) : TailPick :=
  fun i b => if b then (e i (walkPattern j i)).2 else (e i (walkPattern j i)).1

theorem walkPick_injective (e : EdgeChoices)
    (he : ∀ i b, (e i b).1 ≠ (e i b).2) (j : Fin 6) (i : Fin 3) :
    Function.Injective (walkPick e j i) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (he i (walkPattern j i) (by simpa [walkPick] using h)).elim
  · exact (he i (walkPattern j i) (by simpa [walkPick] using h.symm)).elim
  · rfl

/-- Reindex the tail by a permutation of the three axes. -/
def walkReindex {p n : ℕ} (E : TailEmbedding p n) (j : Fin 6) : TailEmbedding p n where
  point x t := E.point x (walkTail j t)
  inj := by
    intro a b h
    have hh : (a.1, walkTail j a.2) = (b.1, walkTail j b.2) := E.inj h
    have h₁ := congrArg (fun z : Vertex p × Tail => z.1) hh
    have h₂ := congrArg (fun z : Vertex p × Tail => z.2) hh
    exact Prod.ext h₁ (walkTail_injective j h₂)
  rect := by
    intro a b c d hab hac had hbc hbd hcd hp ht
    let f : Vertex p × Tail → Vertex p × Tail := fun z => (z.1,walkTail j z.2)
    have hf : Function.Injective f := by
      intro x y h
      have hh : (x.1, walkTail j x.2) = (y.1, walkTail j y.2) := h
      have h₁ := congrArg (fun z : Vertex p × Tail => z.1) hh
      have h₂ := congrArg (fun z : Vertex p × Tail => z.2) hh
      exact Prod.ext h₁ (walkTail_injective j h₂)
    exact E.rect (f a) (f b) (f c) (f d) (hf.ne hab) (hf.ne hac) (hf.ne had)
      (hf.ne hbc) (hf.ne hbd) (hf.ne hcd) hp (fun i => ht (walkLocal j i))

theorem walkReindex_stable {p n : ℕ} (E : TailEmbedding p n) (j : Fin 6)
    (χ : Vertex n → Vertex n → Bool) (hs : E.Stable χ) :
    (walkReindex E j).Stable χ := by
  intro x y a b c d h
  apply hs
  funext i
  exact congrFun h (walkLocal j i)

def physicalWalkEmbedding {p l₀ l₁ l₂ : ℕ}
    (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (e : EdgeChoices) (he : ∀ i b, (e i b).1 ≠ (e i b).2) (j : Fin 6) :
    TailEmbedding p (((p+l₀)+l₁)+l₂) :=
  walkReindex (selectedEmbedding u v w hu hv hw h₀ h₁ h₂ (walkPick e j)
    (walkPick_injective e he j)) j

theorem physicalWalkEmbedding_point {p l₀ l₁ l₂ : ℕ}
    (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (e : EdgeChoices) (he : ∀ i b, (e i b).1 ≠ (e i b).2)
    (j : Fin 6) (x : Vertex p) (t : Tail) :
    (physicalWalkEmbedding u v w hu hv hw h₀ h₁ h₂ e he j).point x t =
      walkPhysicalPoint u v w x e j t := rfl

theorem physicalWalkEmbedding_stable {p l₀ l₁ l₂ : ℕ}
    (u : Fin 4 → Vertex l₀) (v : Fin 4 → Vertex l₁) (w : Fin 4 → Vertex l₂)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (h₀ : Rect (u 0) (u 1) (u 2) (u 3))
    (h₁ : Rect (v 0) (v 1) (v 2) (v 3))
    (h₂ : Rect (w 0) (w 1) (w 2) (w 3))
    (χ : Vertex (((p+l₀)+l₁)+l₂) → Vertex (((p+l₀)+l₁)+l₂) → Bool)
    (ha : ∀ x y, LabelAlignment (crossLabelColour u v w χ x y))
    (e : EdgeChoices) (he : ∀ i b, (e i b).1 ≠ (e i b).2) (j : Fin 6) :
    (physicalWalkEmbedding u v w hu hv hw h₀ h₁ h₂ e he j).Stable χ := by
  intro x y a b c d h
  change crossLabelColour u v w χ x y (walkPicked e j a) (walkPicked e j b) =
    crossLabelColour u v w χ x y (walkPicked e j c) (walkPicked e j d)
  apply ha x y
  intro i
  rcases bool_diff_aligned _ _ _ _ (congrFun h (walkLocal j i)) with hh|hh
  · left
    exact ⟨congrArg (fun b => if b then (e i (walkPattern j i)).2 else (e i (walkPattern j i)).1) hh.1,
      congrArg (fun b => if b then (e i (walkPattern j i)).2 else (e i (walkPattern j i)).1) hh.2⟩
  · right
    exact ⟨congrArg (fun b => if b then (e i (walkPattern j i)).2 else (e i (walkPattern j i)).1) hh.1,
      congrArg (fun b => if b then (e i (walkPattern j i)).2 else (e i (walkPattern j i)).1) hh.2⟩

def walkRecolor {n : ℕ} (χ : Vertex n → Vertex n → Bool) (j : Fin 6) :
    Vertex n → Vertex n → Bool := fun a b => recolor (decide (j.val % 2 = 1)) (χ a b)

theorem physicalWalkEmbedding_recolor_stable {p n : ℕ} (E : TailEmbedding p n)
    (χ : Vertex n → Vertex n → Bool) (h : E.Stable χ) (j : Fin 6) :
    E.Stable (walkRecolor χ j) :=
  fun x y a b c d hd => congrArg (recolor _) (h x y a b c d hd)

theorem walkRecolor_sym {n : ℕ} {χ : Vertex n → Vertex n → Bool}
    (hs : SymColor χ) (j : Fin 6) : SymColor (walkRecolor χ j) :=
  fun a b => congrArg (recolor _) (hs a b)

theorem walkRecolor_noRect {n : ℕ} {χ : Vertex n → Vertex n → Bool}
    (hn : ¬ HasMonoRect χ) (j : Fin 6) : ¬ HasMonoRect (walkRecolor χ j) := by
  rintro ⟨a,b,c,d,hr,hm⟩
  apply hn
  refine ⟨a,b,c,d,hr,?_⟩
  have hi := recolor_injective (decide (j.val % 2 = 1))
  exact ⟨hi hm.1, hi hm.2.1, hi hm.2.2.1, hi hm.2.2.2.1, hi hm.2.2.2.2⟩

end GrahamR
