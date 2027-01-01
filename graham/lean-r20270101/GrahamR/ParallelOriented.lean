import GrahamR.ParallelForces
import GrahamR.ParallelTower

namespace GrahamR.ParallelFinite

open GrahamR Graham

set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000
attribute [local irreducible] axisSize

private def digit5 (a b : Bool) : Fin 3 := if a = b then 1 else if a then 0 else 2
private def lo5 (d : Fin 5 → Fin 3) : Vertex 5 := fun i => decide (d i = 0)
private def hi5 (d : Fin 5 → Fin 3) : Vertex 5 := fun i => decide (d i = 2)
private def dir5 (a b : Vertex 5) : Fin 5 → Fin 3 := fun i => digit5 (a i) (b i)

private def flip5 (d : Fin 5 → Fin 3) : Fin 5 → Fin 3 :=
  fun i => ⟨2 - (d i).val, by have := (d i).isLt; omega⟩

private def Small5 (d : Fin 5 → Fin 3) : Prop :=
  (∀ i, d i = 1) ∨ ∃ i, d i = 0 ∧ ∀ j, j < i → d j = 1

private instance (d : Fin 5 → Fin 3) : Decidable (Small5 d) := by
  unfold Small5
  infer_instance

private theorem small5_or_flip : ∀ d, Small5 d ∨ Small5 (flip5 d) := by
  native_decide

private def Nonzero5 (d : Fin 5 → Fin 3) : Prop := ∃ i, d i ≠ 1

private instance (d : Fin 5 → Fin 3) : Decidable (Nonzero5 d) := by
  unfold Nonzero5
  infer_instance

private theorem small5_card :
    Fintype.card {d : Fin 5 → Fin 3 // Small5 d ∧ Nonzero5 d} = 121 := by
  native_decide

private theorem dir5_nonzero {a b : Vertex 5} (h : a ≠ b) : Nonzero5 (dir5 a b) := by
  classical
  by_contra hn
  apply h
  funext i
  have hi : dir5 a b i = 1 := by
    by_contra hi
    exact hn ⟨i, hi⟩
  cases ha : a i <;> cases hb : b i <;> simp [dir5, digit5, ha, hb] at *

private theorem dir5_flip (a b : Vertex 5) : dir5 b a = flip5 (dir5 a b) := by
  funext i
  cases ha : a i <;> cases hb : b i <;> simp [dir5, digit5, flip5, ha, hb]

private theorem canonical_aligned (a b : Vertex 5) :
    ∀ i, Aligned (a i) (b i) (lo5 (dir5 a b) i) (hi5 (dir5 a b) i) := by
  intro i
  cases ha : a i <;> cases hb : b i <;>
    simp [Aligned, lo5, hi5, dir5, digit5, ha, hb]

private theorem map_bool_balance {n : ℕ} (w : Bool → Vertex n)
    {a b c d : Bool} (h : bitZ a + bitZ b = bitZ c + bitZ d) :
    ∀ i, bitZ (w a i) + bitZ (w b i) = bitZ (w c i) + bitZ (w d i) := by
  have hh : ∀ a b c d : Bool, bitZ a + bitZ b = bitZ c + bitZ d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by decide
  rcases hh _ _ _ _ h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · intro i; rfl
  · intro i; exact add_comm _ _

private noncomputable def offDiagonal {V : Type*} (c : V → V → Bool) (a b : V) : Bool := by
  classical
  exact if a = b then false else c a b

private theorem offDiagonal_same {V : Type*} (c : V → V → Bool) (a : V) :
    offDiagonal c a a = false := by
  classical
  simp [offDiagonal]

private theorem offDiagonal_sym {V : Type*} {c : V → V → Bool} (h : SymColor c) :
    SymColor (offDiagonal c) := by
  classical
  intro a b
  by_cases hab : a = b
  · subst b; rfl
  · simpa [offDiagonal, hab, Ne.symm hab] using h a b

private theorem offDiagonal_rect {n : ℕ} {c : Vertex n → Vertex n → Bool}
    (h : HasMonoRect (offDiagonal c)) : HasMonoRect c := by
  classical
  obtain ⟨a,b,d,e,hr,hm⟩ := h
  refine ⟨a,b,d,e,hr,?_⟩
  simpa [Mono, offDiagonal, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
    hr.2.2.2.2.1, hr.2.2.2.2.2.1] using hm

/-- Select five aligned axes simultaneously for all external words. Two
    external words then have the same internal direction table. -/
theorem forces_pigeon_forbidden (hu : Unsat formula) : Forces (axisSize 5 (2^121) + 121) := by
  classical
  intro original hsOriginal
  by_contra hnOriginal
  let χ := offDiagonal original
  have hs : SymColor χ := offDiagonal_sym hsOriginal
  have hnχ : ¬ HasMonoRect χ := fun hm =>
    hnOriginal ((monoPlane_iff_monoRect hsOriginal).mpr (offDiagonal_rect hm))
  let A := axisSize 5 (2^121)
  let ψ : Vertex 121 → Vertex A → Vertex 121 → Vertex A → Bool :=
    fun x a y b => χ (joinWords a x) (joinWords b y)
  have hc : Fintype.card (Vertex 121) = 2^121 := by simp [Vertex]
  obtain ⟨f,hf,hfb,hfa⟩ := select_axes 5 (2^121) hc ψ
  let sig : Vertex 121 → {d : Fin 5 → Fin 3 // Small5 d ∧ Nonzero5 d} → Bool :=
    fun x d => ψ x (f (lo5 d.val)) x (f (hi5 d.val))
  have hsym (z : Vertex 121) (a b : Vertex A) :
      ψ z a z b = ψ z b z a := hs _ _
  have hnon (z : Vertex 121) : sig z ≠ fun _ => false := by
    intro hz
    have heval (a b : Vertex 5) (hd : Small5 (dir5 a b))
        (hnz : Nonzero5 (dir5 a b)) : ψ z (f a) z (f b) = false := by
      let d : {d : Fin 5 → Fin 3 // Small5 d ∧ Nonzero5 d} := ⟨dir5 a b, hd, hnz⟩
      have hh : ψ z (f a) z (f b) = sig z d :=
        hfa z z a b (lo5 d.val) (hi5 d.val) (canonical_aligned a b)
      exact hh.trans (congrFun hz d)
    have hed (a b : Vertex 5) (hab : a ≠ b) : ψ z (f a) z (f b) = false := by
      rcases small5_or_flip (dir5 a b) with hd | hd
      · exact heval a b hd (dir5_nonzero hab)
      · have hd' : Small5 (dir5 b a) := (dir5_flip a b).symm ▸ hd
        exact (hsym z (f a) (f b)).trans (heval b a hd' (dir5_nonzero (Ne.symm hab)))
    let a : Vertex 5 := fun _ => false
    let b : Vertex 5 := fun i => decide (i = 0)
    let c : Vertex 5 := fun i => decide (i = 1)
    let d : Vertex 5 := fun i => decide (i = 0 ∨ i = 1)
    have hr : Rect a d b c := by
      dsimp [a,b,c,d]
      unfold Rect
      decide
    let G : Vertex 5 → Vertex (A+121) := fun v => joinWords (f v) z
    have hG : Function.Injective G := by
      intro v w h
      exact hf (joinWords_inj h).1
    have hGb (a b c d : Vertex 5) (h : Balance a b c d) :
        Balance (G a) (G b) (G c) (G d) := by
      apply join_balance (hfb _ _ _ _ h)
      intro i; rfl
    have hr' : Rect (G a) (G d) (G b) (G c) :=
      ⟨hG.ne hr.1, hG.ne hr.2.1, hG.ne hr.2.2.1, hG.ne hr.2.2.2.1,
       hG.ne hr.2.2.2.2.1, hG.ne hr.2.2.2.2.2.1,
       hGb _ _ _ _ hr.2.2.2.2.2.2⟩
    have e₁ : χ (G a) (G d) = false := hed a d hr.1
    have e₂ : χ (G a) (G b) = false := hed a b hr.2.1
    have e₃ : χ (G a) (G c) = false := hed a c hr.2.2.1
    have e₄ : χ (G d) (G b) = false := hed d b hr.2.2.2.1
    have e₅ : χ (G d) (G c) = false := hed d c hr.2.2.2.2.1
    have e₆ : χ (G b) (G c) = false := hed b c hr.2.2.2.2.2.1
    exact hnχ ⟨G a, G d, G b, G c, hr',
      e₁.trans e₂.symm, e₁.trans e₃.symm, e₁.trans e₄.symm,
      e₁.trans e₅.symm, e₁.trans e₆.symm⟩
  have hcard : Fintype.card (Vertex 121) =
      Fintype.card ({d : Fin 5 → Fin 3 // Small5 d ∧ Nonzero5 d} → Bool) := by
    simp only [Vertex, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, small5_card]
  obtain ⟨x,y,hxy,he⟩ : ∃ x y, x ≠ y ∧ sig x = sig y := by
    have hi : ¬ Function.Injective sig := by
      intro hi
      have hsur := ((Fintype.bijective_iff_injective_and_card sig).2 ⟨hi,hcard⟩).2
      obtain ⟨z,hz⟩ := hsur (fun _ => false)
      exact hnon z hz
    obtain ⟨x,y,he,hxy⟩ := Function.not_injective_iff.mp hi
    exact ⟨x,y,hxy,he⟩
  have eq_small (a b : Vertex 5) (hd : Small5 (dir5 a b)) (hnz : Nonzero5 (dir5 a b)) :
      ψ x (f a) x (f b) = ψ y (f a) y (f b) := by
    let d : {d : Fin 5 → Fin 3 // Small5 d ∧ Nonzero5 d} := ⟨dir5 a b, hd, hnz⟩
    have ha : ψ x (f a) x (f b) = sig x d :=
      hfa x x a b (lo5 d.val) (hi5 d.val) (canonical_aligned a b)
    have hb : ψ y (f a) y (f b) = sig y d :=
      hfa y y a b (lo5 d.val) (hi5 d.val) (canonical_aligned a b)
    exact ha.trans ((congrFun he d).trans hb.symm)
  have hsames (a b : Vertex 5) : ψ x (f a) x (f b) = ψ y (f a) y (f b) := by
    by_cases hab : a = b
    · subst b
      simp only [ψ, χ, offDiagonal_same]
    · rcases small5_or_flip (dir5 a b) with hd | hd
      · exact eq_small a b hd (dir5_nonzero hab)
      · have hd' : Small5 (dir5 b a) := (dir5_flip a b).symm ▸ hd
        exact (hsym x _ _).trans ((eq_small b a hd' (dir5_nonzero (Ne.symm hab))).trans (hsym y _ _))
  let w : Bool → Vertex 121 := fun s => if s then y else x
  have hw : Function.Injective w := by
    intro s t h
    cases s <;> cases t
    · rfl
    · exact (hxy (by simpa [w] using h)).elim
    · exact (hxy (by simpa [w] using h.symm)).elim
    · rfl
  have hsame (a b : Vertex 5) (s t : Bool) :
      ψ (w s) (f a) (w s) (f b) = ψ (w t) (f a) (w t) (f b) := by
    cases s <;> cases t
    · rfl
    · exact hsames a b
    · exact (hsames a b).symm
    · rfl
  have hal (a b c d : Vertex 5) (s t u v : Bool)
      (hp : ∀ i, Aligned (a i) (b i) (c i) (d i))
      (hl : Aligned s t u v) :
      ψ (w s) (f a) (w t) (f b) = ψ (w u) (f c) (w v) (f d) := by
    rcases hl with ⟨hst,huv⟩ | ⟨hsu,htv⟩
    · subst t
      subst v
      exact (hsame a b s u).trans (hfa (w u) (w u) a b c d hp)
    · subst u
      subst v
      exact hfa (w s) (w t) a b c d hp
  let F : Vertex 6 → Vertex (A+121) :=
    fun a => joinWords (f (Fin.init a)) (w (a (Fin.last 5)))
  have hF : Function.Injective F := by
    intro a b h
    obtain ⟨h₁,h₂⟩ := joinWords_inj h
    have hi := hf h₁
    have hl := hw h₂
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hl
    · exact congrFun hi j
  have hbal : ∀ a b c d, Balance a b c d → Balance (F a) (F b) (F c) (F d) := by
    intro a b c d h
    apply join_balance
    · exact hfb _ _ _ _ (fun i => h i.castSucc)
    · exact map_bool_balance w (h (Fin.last 5))
  have hfa' : ∀ a b c d, aligned a b c d → χ (F a) (F b) = χ (F c) (F d) := by
    intro a b c d h
    exact hal (Fin.init a) (Fin.init b) (Fin.init c) (Fin.init d)
      (a (Fin.last 5)) (b (Fin.last 5)) (c (Fin.last 5)) (d (Fin.last 5))
      (fun i => h i.castSucc) (h (Fin.last 5))
  have hm : HasMonoRect χ := image_mono χ F hF hbal
    (parallel_of_unsat hu _ (fun a b => hs _ _) hfa')
  exact hnχ hm

end GrahamR.ParallelFinite
