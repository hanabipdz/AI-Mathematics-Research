import GrahamR.ParallelSelection

namespace GrahamR
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def rectSize : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, N =>
    let A := rectSize m (N*4)
    A + (3 * tableBits 0 (N*2^A) + 2)

def LabelBal {m : ℕ} (a b c d : Fin m → Fin 4) : Prop :=
  ∀ i, QuadBal (a i) (b i) (c i) (d i)

def LabelAligned {m : ℕ} (a b c d : Fin m → Fin 4) : Prop :=
  ∀ i, Aligned (a i) (b i) (c i) (d i)

private theorem rect_balance_word {L : ℕ} (w : Fin 4 → Vertex L)
    (hw : Rect (w 0) (w 1) (w 2) (w 3)) {a b c d : Fin 4}
    (h : QuadBal a b c d) : Balance (w a) (w b) (w c) (w d) := by
  intro i
  exact quad_preserves_bits a b c d (fun j => w j i) (hw.2.2.2.2.2.2 i) h

private theorem select_rectangle {X : Type*} [Fintype X] {L : ℕ}
    (hL : 3 * tableBits 0 (Fintype.card X) + 2 ≤ L)
    (χ : X → Vertex L → X → Vertex L → Bool)
    (hs : ∀ x a y b, χ x a y b = χ y b x a) :
    ∃ w : Fin 4 → Vertex L, Function.Injective w ∧ Rect (w 0) (w 1) (w 2) (w 3) ∧
      ∀ x y i j, χ x (w i) y (w i) = χ x (w j) y (w j) := by
  let ψ : ColoringX X 0 L := fun x _ a y _ b => χ x a y b
  have hsym : ColorSymX ψ := fun x a z y b z' => hs x z y z'
  have hstab : StableAtX ψ := by intro x y z a b c d h; rfl
  obtain ⟨w,hw,hr,ht⟩ := select_fourX hL ψ hsym hstab
  exact ⟨w,hw,hr,fun x y i j => ht x y (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) i j⟩

/-- Select stable physical rectangles, preserving the balance of the abstract
    product of four-element labels. -/
theorem select_rectangles (m N : ℕ) {X : Type*} [Fintype X] (hX : Fintype.card X = N)
    (χ : X → Vertex (rectSize m N) → X → Vertex (rectSize m N) → Bool)
    (hs : ∀ x a y b, χ x a y b = χ y b x a) :
    ∃ f : (Fin m → Fin 4) → Vertex (rectSize m N), Function.Injective f ∧
      (∀ a b c d, LabelBal a b c d → Balance (f a) (f b) (f c) (f d)) ∧
      ∀ x y a b c d, LabelAligned a b c d → χ x (f a) y (f b) = χ x (f c) y (f d) := by
  classical
  induction m generalizing N X with
  | zero =>
    let f : (Fin 0 → Fin 4) → Vertex (rectSize 0 N) := fun _ i => Fin.elim0 i
    refine ⟨f,?_,?_,?_⟩
    · intro a b _; exact Subsingleton.elim _ _
    · intro a b c d h i; exact Fin.elim0 i
    · intro x y a b c d h
      have : a = c := Subsingleton.elim _ _
      have : b = d := Subsingleton.elim _ _
      simp_all
  | succ m ih =>
    let A := rectSize m (N*4)
    let L := 3 * tableBits 0 (N*2^A) + 2
    let ψ₀ : (X × Vertex A) → Vertex L → (X × Vertex A) → Vertex L → Bool :=
      fun xa s yb t => χ xa.1 (joinWords xa.2 s) yb.1 (joinWords yb.2 t)
    have hc : Fintype.card (X × Vertex A) = N * 2^A := by
      simp [Fintype.card_prod, Vertex, hX]
    have hs₀ : ∀ x a y b, ψ₀ x a y b = ψ₀ y b x a := fun x a y b => hs _ _ _ _
    obtain ⟨w,hw,hr,ht⟩ := select_rectangle (X := X × Vertex A) (L := L)
      (by rw [hc]) ψ₀ hs₀
    have hxb : Fintype.card (X × Fin 4) = N*4 := by simp [hX]
    let ψ : (X × Fin 4) → Vertex A → (X × Fin 4) → Vertex A → Bool :=
      fun xs a yt b => χ xs.1 (joinWords a (w xs.2)) yt.1 (joinWords b (w yt.2))
    have hsψ : ∀ x a y b, ψ x a y b = ψ y b x a := fun x a y b => hs _ _ _ _
    obtain ⟨g,hg,hgb,hgs⟩ := ih (N*4) hxb ψ hsψ
    let f : (Fin (m+1) → Fin 4) → Vertex (rectSize (m+1) N) :=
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
      · exact rect_balance_word w hr (h (Fin.last m))
    · intro x y a b c d h
      calc
        _ = χ x (joinWords (g (Fin.init a)) (w (c (Fin.last m))))
              y (joinWords (g (Fin.init b)) (w (d (Fin.last m)))) :=
          aligned_switch (h (Fin.last m))
            (fun s t => χ x (joinWords (g (Fin.init a)) (w s))
              y (joinWords (g (Fin.init b)) (w t)))
            (fun s t => ht (x,g (Fin.init a)) (y,g (Fin.init b)) s t)
        _ = _ := hgs (x,c (Fin.last m)) (y,d (Fin.last m))
          (Fin.init a) (Fin.init b) (Fin.init c) (Fin.init d) (fun i => h i.castSucc)

end GrahamR
