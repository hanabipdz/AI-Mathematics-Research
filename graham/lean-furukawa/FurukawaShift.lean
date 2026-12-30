import Mathlib

namespace GrahamFurukawa

abbrev Word (d : ℕ) := Fin d → Bool

def lo (j : Fin 6) : Fin 13 := ⟨2*j.val, by omega⟩
def hi (j : Fin 6) : Fin 13 := ⟨2*j.val+2, by omega⟩

def slot (i : Fin 6) (b : Bool) : Fin 12 :=
  ⟨2*i.val + (if b then 1 else 0), by cases b <;> simp <;> omega⟩

def skip (o : Fin 13) (k : Fin 12) : Fin 13 :=
  ⟨if k.val < o.val then k.val else k.val + 1, by
    split_ifs <;> have := k.isLt <;> omega⟩

theorem shift_slot (j i : Fin 6) (x : Word 6) (hx : x j = false) :
    skip (lo j) (slot i (x i)) =
      skip (hi j) (slot i ((Function.update x j true) i)) := by
  classical
  by_cases h : i = j
  · subst i
    apply Fin.ext
    simp only [Function.update_self, hx, slot, skip, lo, hi,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  · have hu : (Function.update x j true) i = x i := by simp [h]
    rw [hu]
    apply Fin.ext
    simp only [slot, skip, lo, hi]
    split_ifs <;> omega

noncomputable def placed {n : ℕ} (t : Fin 13 → Fin n)
    (o : Fin 13) (x : Word 6) : Word n :=
  fun k => @decide (∃ i : Fin 6, k = t (skip o (slot i (x i)))) (Classical.propDecidable _)

theorem placed_shift {n : ℕ} (t : Fin 13 → Fin n) (j : Fin 6)
    (x : Word 6) (hx : x j = false) :
    placed t (lo j) x = placed t (hi j) (Function.update x j true) := by
  classical
  funext k
  apply Bool.eq_iff_iff.mpr
  simp only [placed, decide_eq_true_eq, shift_slot j _ x hx]

/-- Changing a common, fixed coordinate of an edge does not change its
colour when the colourings on all copies agree. -/
theorem common_update
    {V : Type*} (f : Fin 13 → Word 6 → V) (χ : V → V → Bool)
    (hs : ∀ j x, x j = false →
      f (lo j) x = f (hi j) (Function.update x j true))
    (hh : ∀ a b x y, χ (f a x) (f a y) = χ (f b x) (f b y))
    (x y : Word 6) (j : Fin 6) (h : x j = y j) (b : Bool) :
    χ (f 12 x) (f 12 y) =
      χ (f 12 (Function.update x j b)) (f 12 (Function.update y j b)) := by
  classical
  have forward (u v : Word 6) (hu : u j = false) (hv : v j = false) :
      χ (f 12 u) (f 12 v) =
        χ (f 12 (Function.update u j true)) (f 12 (Function.update v j true)) := by
    calc
      _ = χ (f (lo j) u) (f (lo j) v) := hh _ _ _ _
      _ = χ (f (hi j) (Function.update u j true))
          (f (hi j) (Function.update v j true)) := by rw [hs j u hu, hs j v hv]
      _ = _ := hh _ _ _ _
  cases hx : x j <;> cases hb : b
  · have hy : y j = false := h.symm.trans hx
    have ex : Function.update x j false = x := by
      ext i
      by_cases e : i = j
      · subst i; simp [hx]
      · simp [e]
    have ey : Function.update y j false = y := by
      ext i
      by_cases e : i = j
      · subst i; simp [hy]
      · simp [e]
    rw [ex, ey]
  · have hy : y j = false := h.symm.trans hx
    exact forward x y hx hy
  · have hy : y j = true := h.symm.trans hx
    have hu : (Function.update x j false) j = false := by simp
    have hv : (Function.update y j false) j = false := by simp
    have e1 : Function.update (Function.update x j false) j true = x := by
      ext i
      by_cases e : i = j
      · subst i; simp [hx]
      · simp [e]
    have e2 : Function.update (Function.update y j false) j true = y := by
      ext i
      by_cases e : i = j
      · subst i; simp [hy]
      · simp [e]
    have hf := forward _ _ hu hv
    rw [e1, e2] at hf
    exact hf.symm
  · have hy : y j = true := h.symm.trans hx
    have ex : Function.update x j true = x := by
      ext i
      by_cases e : i = j
      · subst i; simp [hx]
      · simp [e]
    have ey : Function.update y j true = y := by
      ext i
      by_cases e : i = j
      · subst i; simp [hy]
      · simp [e]
    rw [ex, ey]

def patch (s : Finset (Fin 6)) (x x' : Word 6) : Word 6 :=
  fun i => if i ∈ s then x' i else x i

theorem patch_insert (s : Finset (Fin 6)) (x x' : Word 6) (j : Fin 6) :
    patch (insert j s) x x' = Function.update (patch s x x') j (x' j) := by
  classical
  ext i
  by_cases h : i = j
  · subst i
    simp [patch]
  · simp [patch, h]

/-- If two ordered edges have the same oriented direction, their colours
agree in the base copy. The hypotheses allow a simultaneous reversal of
both endpoints when applying this result separately. -/
theorem parallel_colour
    {V : Type*} (f : Fin 13 → Word 6 → V) (χ : V → V → Bool)
    (hs : ∀ j x, x j = false →
      f (lo j) x = f (hi j) (Function.update x j true))
    (hh : ∀ a b x y, χ (f a x) (f a y) = χ (f b x) (f b y))
    (x y x' y' : Word 6)
    (hd : ∀ i, x i ≠ y i → x' i = x i ∧ y' i = y i)
    (he : ∀ i, x i = y i → x' i = y' i) :
    χ (f 12 x) (f 12 y) = χ (f 12 x') (f 12 y') := by
  classical
  have aux (s : Finset (Fin 6)) (hs' : ∀ i ∈ s, x i = y i ∧ x' i = y' i) :
      χ (f 12 x) (f 12 y) = χ (f 12 (patch s x x')) (f 12 (patch s y y')) := by
    induction s using Finset.induction_on with
    | empty =>
      have h1 : patch ∅ x x' = x := by ext i; simp [patch]
      have h2 : patch ∅ y y' = y := by ext i; simp [patch]
      rw [h1, h2]
    | @insert j s hj ih =>
      have hi := ih (fun i hi => hs' i (Finset.mem_insert_of_mem hi))
      have hj' := hs' j (Finset.mem_insert_self _ _)
      have hv : patch s x x' j = patch s y y' j := by simpa [patch, hj] using hj'.1
      have hu := common_update f χ hs hh (patch s x x') (patch s y y') j hv (x' j)
      rw [patch_insert, patch_insert]
      rw [← hj'.2]
      exact hi.trans hu
  let s := Finset.univ.filter (fun i => x i = y i)
  have hs' : ∀ i ∈ s, x i = y i ∧ x' i = y' i := by
    intro i hi
    have h : x i = y i := (Finset.mem_filter.mp hi).2
    exact ⟨h, he i h⟩
  have h1 : patch s x x' = x' := by
    ext i
    by_cases h : x i = y i
    · simp [patch, s, h]
    · simp [patch, s, h, (hd i h).1]
  have h2 : patch s y y' = y' := by
    ext i
    by_cases h : x i = y i
    · simp [patch, s, h]
    · simp [patch, s, h, (hd i h).2]
  simpa only [h1, h2] using aux s hs'

end GrahamFurukawa

#print axioms GrahamFurukawa.placed_shift
#print axioms GrahamFurukawa.parallel_colour

namespace GrahamFurukawa

theorem skip_injective (o : Fin 13) : Function.Injective (skip o) := by
  intro a b h
  apply Fin.ext
  have hh := congrArg Fin.val h
  simp only [skip] at hh
  split_ifs at hh <;> omega

theorem slot_injective {i j : Fin 6} {a b : Bool}
    (h : slot i a = slot j b) : i = j ∧ a = b := by
  have hh := congrArg Fin.val h
  simp only [slot] at hh
  cases a <;> cases b <;> simp at hh ⊢
  all_goals first | (apply Fin.ext; omega) | omega

theorem placed_at {n : ℕ} (t : Fin 13 → Fin n)
    (ht : Function.Injective t) (o : Fin 13) (x : Word 6)
    (i : Fin 6) (b : Bool) :
    placed t o x (t (skip o (slot i b))) = true ↔ x i = b := by
  classical
  simp only [placed, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    have he := slot_injective (skip_injective o (ht hj))
    rcases he with ⟨rfl, he⟩
    exact he.symm
  · intro h
    exact ⟨i, by rw [h]⟩

theorem placed_value {n : ℕ} (t : Fin 13 → Fin n)
    (ht : Function.Injective t) (o : Fin 13) (x : Word 6)
    (i : Fin 6) (b : Bool) :
    placed t o x (t (skip o (slot i b))) = decide (x i = b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [placed_at t ht, decide_eq_true_eq]

theorem placed_injective {n : ℕ} (t : Fin 13 → Fin n)
    (ht : Function.Injective t) (o : Fin 13) :
    Function.Injective (placed t o) := by
  classical
  intro x y h
  funext i
  have hx : placed t o x (t (skip o (slot i (x i)))) = true :=
    (placed_at t ht o x i (x i)).mpr rfl
  rw [h] at hx
  exact ((placed_at t ht o y i (x i)).mp hx).symm

end GrahamFurukawa
