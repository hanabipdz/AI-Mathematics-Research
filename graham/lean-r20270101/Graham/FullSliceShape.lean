import Graham.ProfileExtraction
import Graham.Semantics

namespace Graham

/-- An edge joining the two rows with nonzero difference on every tail axis. -/
def FullEdge (a b : Vertex 5) : Prop :=
  a 3 = b 3 ∧ a 4 ≠ b 4 ∧
    ∀ i : Fin 3, a ⟨i.val, by omega⟩ ≠ b ⟨i.val, by omega⟩

/-- A horizontal edge with zero tail difference in the specified row. -/
def FlatEdge (a b : Vertex 5) (s : Bool) : Prop :=
  a 3 ≠ b 3 ∧ a 4 = s ∧ b 4 = s ∧
    tailOf (by decide : 3 ≤ 5) a = tailOf (by decide : 3 ≤ 5) b

instance (a b : Vertex 5) : Decidable (FullEdge a b) := by
  unfold FullEdge
  infer_instance

instance (a b : Vertex 5) (s : Bool) : Decidable (FlatEdge a b s) := by
  unfold FlatEdge
  infer_instance

def Edges5 (P : Vertex 5 → Vertex 5 → Prop) (a b c d : Vertex 5) : Prop :=
  P a b ∨ P a c ∨ P a d ∨ P b c ∨ P b d ∨ P c d

instance (P : Vertex 5 → Vertex 5 → Prop) [DecidableRel P]
    (a b c d : Vertex 5) : Decidable (Edges5 P a b c d) := by
  unfold Edges5
  infer_instance

/-- A rectangle meeting a full-support row edge either lies in one
    column or contains both zero-tail horizontal edges. -/
theorem rect_full_shape : ∀ a b c d : Vertex 5, Rect a b c d →
    Edges5 FullEdge a b c d →
    (a 3 = b 3 ∧ a 3 = c 3 ∧ a 3 = d 3) ∨
    (Edges5 (fun x y => FlatEdge x y false) a b c d ∧
     Edges5 (fun x y => FlatEdge x y true) a b c d) := by
  native_decide

def FullSliceKey : EdgeKey → Prop
  | .slice d _ => ∀ i : Fin 3, d i ≠ 0
  | _ => False

instance (k : EdgeKey) : Decidable (FullSliceKey k) := by
  cases k <;> unfold FullSliceKey <;> infer_instance

theorem full_key_edge : ∀ a b : Vertex 5,
    FullSliceKey (key5 0 a b) → FullEdge a b := by
  native_decide

theorem flat_key : ∀ (a b : Vertex 5) (s : Bool), FlatEdge a b s →
    key5 0 a b = .horizontal (fun _ => 0) s := by
  native_decide

theorem edges5_const {f : EdgeKey → Bool} {a b c d : Vertex 5} {e : Bool}
    {P : Vertex 5 → Vertex 5 → Prop} (h : Edges5 P a b c d)
    (hp : ∀ x y, P x y → color5 0 f x y = e)
    (hm : Mono (color5 0 f) a b c d) : color5 0 f a b = e := by
  rcases hm with ⟨h1,h2,h3,h4,h5⟩
  rcases h with h|h|h|h|h|h
  · exact hp _ _ h
  · exact h1.trans (hp _ _ h)
  · exact h2.trans (hp _ _ h)
  · exact h3.trans (hp _ _ h)
  · exact h4.trans (hp _ _ h)
  · exact h5.trans (hp _ _ h)

/-- Changing full-support slice colours preserves the five-cube provided
    the individual columns remain valid and the changes preserve the central
    colour in the indicated direction. -/
theorem local5_replace_full {g : ℕ} {f f' : EdgeKey → Bool} {e : Bool}
    (hf : Local5 g 0 f)
    (hsame : ∀ k, ¬ FullSliceKey k → f' k = f k)
    (hkeep : ∀ k, FullSliceKey k → f' k = e → f k = e)
    (hflat : ∀ s, f (.horizontal (fun _ => 0) s) = e)
    (hcol : ∀ a b c d : Vertex 5, Rect a b c d →
      a 3 = b 3 → a 3 = c 3 → a 3 = d 3 → ¬ Mono (color5 0 f') a b c d) :
    Local5 g 0 f' := by
  have same (a b : Vertex 5) (h : ¬ FullEdge a b) :
      color5 0 f' a b = color5 0 f a b := by
    exact hsame _ (fun hh => h (full_key_edge _ _ hh))
  have keep (a b : Vertex 5) (h : color5 0 f' a b = e) :
      color5 0 f a b = e := by
    by_cases hh : FullSliceKey (key5 0 a b)
    · exact hkeep _ hh h
    · exact (hsame _ hh).symm.trans h
  have flat (s : Bool) (a b : Vertex 5) (h : FlatEdge a b s) :
      color5 0 f' a b = e := by
    unfold color5
    rw [flat_key _ _ _ h]
    exact (hsame _ (by simp [FullSliceKey])).trans (hflat s)
  refine ⟨?_, ?_⟩
  · intro i
    exact (hsame _ (by simp [FullSliceKey])).trans (hf.1 i)
  · intro a b c d hr hm
    by_cases he : Edges5 FullEdge a b c d
    · rcases rect_full_shape a b c d hr he with h|h
      · exact hcol a b c d hr h.1 h.2.1 h.2.2 hm
      · have heq : color5 0 f' a b = e :=
          edges5_const h.1 (flat false) hm
        rcases hm with ⟨h1,h2,h3,h4,h5⟩
        have h0' : color5 0 f' a b = e := heq
        have h1' := h1.symm.trans h0'
        have h2' := h2.symm.trans h0'
        have h3' := h3.symm.trans h0'
        have h4' := h4.symm.trans h0'
        have h5' := h5.symm.trans h0'
        apply hf.2 a b c d hr
        exact ⟨(keep _ _ h0').trans (keep _ _ h1').symm,
          (keep _ _ h0').trans (keep _ _ h2').symm,
          (keep _ _ h0').trans (keep _ _ h3').symm,
          (keep _ _ h0').trans (keep _ _ h4').symm,
          (keep _ _ h0').trans (keep _ _ h5').symm⟩
    · have hab : ¬ FullEdge a b := fun h => he (Or.inl h)
      have hac : ¬ FullEdge a c := fun h => he (Or.inr (Or.inl h))
      have had : ¬ FullEdge a d := fun h => he (Or.inr (Or.inr (Or.inl h)))
      have hbc : ¬ FullEdge b c := fun h => he (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hbd : ¬ FullEdge b d := fun h => he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      have hcd : ¬ FullEdge c d := fun h => he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      apply hf.2 a b c d hr
      simpa only [Mono, same _ _ hab, same _ _ hac, same _ _ had,
        same _ _ hbc, same _ _ hbd, same _ _ hcd] using hm

end Graham
