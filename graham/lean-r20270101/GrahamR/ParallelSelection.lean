import GrahamR.Blocks
import Mathlib.Data.Fintype.Pigeonhole

namespace GrahamR

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Number of coordinates used to select a stable binary cube. -/
def axisSize : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, N =>
    let a := axisSize m (N*2)
    a + ((N * 2^a)^2 + 1)

/-- Two words with identical edge tables on a finite prefix. -/
theorem select_two {X : Type*} [Fintype X] {L : ℕ}
    (hL : (Fintype.card X)^2 < L)
    (χ : X → Vertex L → X → Vertex L → Bool) :
    ∃ w : Bool → Vertex L, Function.Injective w ∧
      ∀ x y s t, χ x (w s) y (w s) = χ x (w t) y (w t) := by
  classical
  let T : Vertex L → X → X → Bool := fun z x y => χ x z y z
  have hc : Fintype.card (X → X → Bool) < Fintype.card (Vertex L) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Vertex]
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by simpa [pow_two] using hL)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt T hc
  let w : Bool → Vertex L := fun s => if s then b else a
  have hw : Function.Injective w := by
    intro s t h
    cases s <;> cases t
    · rfl
    · exact (hab (by simpa [w] using h)).elim
    · exact (hab (by simpa [w] using h.symm)).elim
    · rfl
  refine ⟨w,hw,?_⟩
  intro x y s t
  have hh : χ x a y a = χ x b y b := congrFun (congrFun he x) y
  cases s <;> cases t
  · rfl
  · exact hh
  · exact hh.symm
  · rfl

private theorem bool_balance {a b c d : Bool}
    (h : bitZ a + bitZ b = bitZ c + bitZ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hh : ∀ a b c d : Bool, bitZ a + bitZ b = bitZ c + bitZ d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by decide
  exact hh a b c d h

private theorem balance_word {L : ℕ} (w : Bool → Vertex L) {a b c d : Bool}
    (h : bitZ a + bitZ b = bitZ c + bitZ d) : Balance (w a) (w b) (w c) (w d) := by
  rcases bool_balance h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · intro i; rfl
  · intro i; exact add_comm _ _

/-- A binary cube whose edge colours depend only on the oriented differences,
    with arbitrary external prefix endpoints. The embedding preserves balance. -/
theorem select_axes (m N : ℕ) {X : Type*} [Fintype X] (hX : Fintype.card X = N)
    (χ : X → Vertex (axisSize m N) → X → Vertex (axisSize m N) → Bool) :
    ∃ f : Vertex m → Vertex (axisSize m N), Function.Injective f ∧
      (∀ a b c d, Balance a b c d → Balance (f a) (f b) (f c) (f d)) ∧
      ∀ x y a b c d, (∀ i, Aligned (a i) (b i) (c i) (d i)) →
        χ x (f a) y (f b) = χ x (f c) y (f d) := by
  classical
  induction m generalizing N X with
  | zero =>
    let f : Vertex 0 → Vertex (axisSize 0 N) := fun _ i => Fin.elim0 i
    refine ⟨f,?_,?_,?_⟩
    · intro a b _; exact Subsingleton.elim _ _
    · intro a b c d h i; exact Fin.elim0 i
    · intro x y a b c d h
      have : a = c := Subsingleton.elim _ _
      have : b = d := Subsingleton.elim _ _
      simp_all
  | succ m ih =>
    let A := axisSize m (N*2)
    let L := (N * 2^A)^2 + 1
    have he : axisSize (m+1) N = A + L := rfl
    let ψ₀ : (X × Vertex A) → Vertex L → (X × Vertex A) → Vertex L → Bool :=
      fun xa s yb t => χ xa.1 (joinWords xa.2 s) yb.1 (joinWords yb.2 t)
    have hc : Fintype.card (X × Vertex A) = N * 2^A := by
      simp [Fintype.card_prod, Vertex, hX]
    obtain ⟨w,hw,hs⟩ := select_two (X := X × Vertex A) (L := L)
      (by rw [hc]; exact Nat.lt_succ_self _) ψ₀
    have hxb : Fintype.card (X × Bool) = N*2 := by simp [hX]
    let ψ : (X × Bool) → Vertex A → (X × Bool) → Vertex A → Bool :=
      fun xs a yt b => χ xs.1 (joinWords a (w xs.2)) yt.1 (joinWords b (w yt.2))
    obtain ⟨g,hg,hgb,hgs⟩ := ih (N*2) hxb ψ
    let f : Vertex (m+1) → Vertex (axisSize (m+1) N) :=
      fun a => joinWords (g (Fin.init a)) (w (a (Fin.last m)))
    refine ⟨f,?_,?_,?_⟩
    · intro a b h
      obtain ⟨h₁,h₂⟩ := joinWords_inj h
      have h₁' := hg h₁
      have h₂' := hw h₂
      rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b]
      rw [h₁', h₂']
    · intro a b c d h
      apply join_balance
      · exact hgb _ _ _ _ (fun i => h i.castSucc)
      · exact balance_word w (h (Fin.last m))
    · intro x y a b c d h
      calc
        _ = χ x (joinWords (g (Fin.init a)) (w (c (Fin.last m))))
              y (joinWords (g (Fin.init b)) (w (d (Fin.last m)))) :=
          aligned_switch (h (Fin.last m))
            (fun s t => χ x (joinWords (g (Fin.init a)) (w s))
              y (joinWords (g (Fin.init b)) (w t)))
            (fun s t => hs (x,g (Fin.init a)) (y,g (Fin.init b)) s t)
        _ = _ := hgs (x,c (Fin.last m)) (y,d (Fin.last m))
          (Fin.init a) (Fin.init b) (Fin.init c) (Fin.init d) (fun i => h i.castSucc)

end GrahamR
