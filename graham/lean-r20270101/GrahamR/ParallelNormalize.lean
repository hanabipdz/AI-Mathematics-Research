import Mathlib.Data.Fintype.Perm
import GrahamR.ParallelSemantic

namespace GrahamR.ParallelFinite
open Graham
set_option maxHeartbeats 0

def rename (e : Equiv.Perm (Fin 6)) (a : Vertex 6) : Vertex 6 := fun i => a (e.symm i)

theorem rename_inj (e : Equiv.Perm (Fin 6)) : Function.Injective (rename e) := by
  intro a b h
  funext i
  have hh := congrFun h (e i)
  simpa only [rename, Equiv.symm_apply_apply] using hh

theorem rename_rect (e : Equiv.Perm (Fin 6)) {a b c d : Vertex 6}
    (h : Rect a b c d) : Rect (rename e a) (rename e b) (rename e c) (rename e d) := by
  have hi := rename_inj e
  exact ⟨hi.ne h.1, hi.ne h.2.1, hi.ne h.2.2.1, hi.ne h.2.2.2.1,
    hi.ne h.2.2.2.2.1, hi.ne h.2.2.2.2.2.1, fun i => h.2.2.2.2.2.2 (e.symm i)⟩

theorem rename_axis (e : Equiv.Perm (Fin 6)) (i : Fin 6) :
    rename e (axis i) = axis (e i) := by
  funext j
  simp only [rename, axis, Equiv.symm_apply_eq]

def twist (b c : Bool) : Bool := if b then !c else c

theorem twist_inj (b : Bool) : Function.Injective (twist b) := by
  cases b <;> intro x y h
  · exact h
  · cases x <;> cases y <;> simp_all [twist]

theorem twist_self (b : Bool) : twist b b = false := by cases b <;> rfl

theorem find_axes : ∀ f : Fin 6 → Bool, ∃ e : Equiv.Perm (Fin 6),
    ∀ i : Fin 3, f (e (first3 i)) = f (e 0) := by native_decide

/-- Remove the normalization on the three unit directions. -/
theorem parallel_of_unsat (hu : Unsat formula)
    (χ : Vertex 6 → Vertex 6 → Bool) (hs : SymColor χ)
    (ha : ∀ a b c d, aligned a b c d → χ a b = χ c d) : HasMonoRect χ := by
  classical
  obtain ⟨e,he⟩ := find_axes (fun i => χ (fun _ => false) (axis i))
  let z := χ (fun _ => false) (axis (e 0))
  let ψ : Vertex 6 → Vertex 6 → Bool := fun a b => twist z (χ (rename e a) (rename e b))
  have hs' : SymColor ψ := fun a b => congrArg (twist z) (hs _ _)
  have ha' : ∀ a b c d, aligned a b c d → ψ a b = ψ c d := by
    intro a b c d h
    apply congrArg (twist z)
    apply ha
    intro i
    exact h (e.symm i)
  have hz' : ∀ i : Fin 3, ψ (fun _ => false) (axis (first3 i)) = false := by
    intro i
    change twist z (χ (fun _ => false) (rename e (axis (first3 i)))) = false
    rw [rename_axis, he i]
    exact twist_self z
  obtain ⟨a,b,c,d,hr,hm⟩ := fixed_parallel hu ψ hs' ha' hz'
  refine ⟨_,_,_,_,rename_rect e hr,?_⟩
  unfold Mono at *
  exact ⟨twist_inj z hm.1, twist_inj z hm.2.1, twist_inj z hm.2.2.1,
    twist_inj z hm.2.2.2.1, twist_inj z hm.2.2.2.2⟩

end GrahamR.ParallelFinite
