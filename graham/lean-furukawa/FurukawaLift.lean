import Graham.Geometry
import Graham.FurukawaShift

namespace GrahamFurukawa
open Graham

theorem bit_map_balanced (g : Bool → Bool) (a b c d : Bool)
    (h : bitZ a + bitZ b = bitZ c + bitZ d) :
    bitZ (g a) + bitZ (g b) = bitZ (g c) + bitZ (g d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [bitZ] <;> omega

theorem placed_rect {n : ℕ} (t : Fin 13 → Fin n)
    (ht : Function.Injective t) (o : Fin 13) {a b c d : Word 6}
    (h : Rect a b c d) :
    Rect (placed t o a) (placed t o b) (placed t o c) (placed t o d) := by
  classical
  rcases h with ⟨hab,hac,had,hbc,hbd,hcd,he⟩
  have inj := placed_injective t ht o
  refine ⟨fun h => hab (inj h), fun h => hac (inj h), fun h => had (inj h),
    fun h => hbc (inj h), fun h => hbd (inj h), fun h => hcd (inj h), ?_⟩
  intro k
  by_cases hk : ∃ i : Fin 6, ∃ b : Bool, k = t (skip o (slot i b))
  · obtain ⟨i,z,hk⟩ := hk
    subst k
    simp only [placed_value t ht]
    exact bit_map_balanced (fun v => decide (v = z)) _ _ _ _ (he i)
  · have hv (w : Word 6) : placed t o w k = false := by
      have hn : ¬ ∃ i, k = t (skip o (slot i (w i))) :=
        fun ⟨i,hi⟩ => hk ⟨i,w i,hi⟩
      simp [placed, hn]
    simp only [hv]

theorem lift_mono {n : ℕ} (t : Fin 13 → Fin n) (ht : Function.Injective t)
    (o : Fin 13) (χ : Word n → Word n → Bool)
    (h : HasMonoRect (fun x y => χ (placed t o x) (placed t o y))) :
    HasMonoRect χ := by
  obtain ⟨a,b,c,d,hr,hm⟩ := h
  exact ⟨placed t o a, placed t o b, placed t o c, placed t o d,
    placed_rect t ht o hr, hm⟩

/-- The finite six-dimensional parallel-edge lemma used in Furukawa's proof. -/
def ParallelSeed : Prop :=
  ∀ ψ : Word 6 → Word 6 → Bool, SymColor ψ →
    (∀ x y x' y', (∀ i, x i ≠ y i → x' i = x i ∧ y' i = y i) →
      (∀ i, x i = y i → x' i = y' i) → ψ x y = ψ x' y') → HasMonoRect ψ

/-- A homogeneous collection of thirteen coordinates for each edge coloring. -/
def HomogeneousCopies (n : ℕ) : Prop :=
  ∀ χ : Word n → Word n → Bool, SymColor χ →
    ∃ t : Fin 13 → Fin n, Function.Injective t ∧
      ∀ a b x y, χ (placed t a x) (placed t a y) = χ (placed t b x) (placed t b y)

theorem forces_of_copies {n : ℕ} (seed : ParallelSeed) (hc : HomogeneousCopies n) :
    Forces n := by
  intro χ hs
  obtain ⟨t,ht,hh⟩ := hc χ hs
  let ψ := fun x y => χ (placed t 12 x) (placed t 12 y)
  have hp : SymColor ψ := fun x y => hs _ _
  have hm : HasMonoRect ψ := seed ψ hp
    (fun x y x' y' hd he => parallel_colour (placed t) χ
      (fun j x hx => placed_shift t j x hx) hh x y x' y' hd he)
  exact (monoPlane_iff_monoRect hs).2 (lift_mono t ht 12 χ hm)

/-- The coloring associated with an ordered choice of twelve coordinates. -/
noncomputable def place12 {n : ℕ} (u : Fin 12 → Fin n) (x : Word 6) : Word n :=
  fun k => @decide (∃ i : Fin 6, k = u (slot i (x i))) (Classical.propDecidable _)

/-- Ordered 12-uniform Ramsey property, with edge-color patterns as colors. -/
def Ramsey12 (n : ℕ) : Prop :=
  ∀ c : (Fin 12 → Fin n) → (Word 6 → Word 6 → Bool),
    ∃ t : Fin 13 → Fin n, Function.Injective t ∧
      ∀ a b, c (t ∘ skip a) = c (t ∘ skip b)

theorem copies_of_ramsey {n : ℕ} (hr : Ramsey12 n) : HomogeneousCopies n := by
  intro χ hs
  obtain ⟨t,ht,hh⟩ := hr (fun u x y => χ (place12 u x) (place12 u y))
  exact ⟨t,ht,fun a b x y => congrFun (congrFun (hh a b) x) y⟩

theorem forces_of_ramsey {n : ℕ} (seed : ParallelSeed) (hr : Ramsey12 n) :
    Forces n := forces_of_copies seed (copies_of_ramsey hr)

end GrahamFurukawa

#print axioms GrahamFurukawa.placed_rect
#print axioms GrahamFurukawa.forces_of_copies

#print axioms GrahamFurukawa.forces_of_ramsey
