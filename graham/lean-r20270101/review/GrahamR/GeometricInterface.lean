import GrahamR.Tower

namespace GrahamR.GeometricInterface

/-- Extend a vertex by zero coordinates. -/
def pad {n m : ℕ} (_h : n ≤ m) (x : Vertex n) : Vertex m :=
  fun i => if hi : i.val < n then x ⟨i.val, hi⟩ else false

theorem pad_injective {n m : ℕ} (h : n ≤ m) : Function.Injective (pad h) := by
  intro x y hxy
  funext i
  have he := congrFun hxy (Fin.castLE h i)
  simpa [pad, i.isLt] using he

theorem pad_rect {n m : ℕ} (h : n ≤ m) {a b c d : Vertex n}
    (hr : Rect a b c d) : Rect (pad h a) (pad h b) (pad h c) (pad h d) := by
  refine ⟨(pad_injective h).ne hr.1, (pad_injective h).ne hr.2.1,
    (pad_injective h).ne hr.2.2.1, (pad_injective h).ne hr.2.2.2.1,
    (pad_injective h).ne hr.2.2.2.2.1, (pad_injective h).ne hr.2.2.2.2.2.1, ?_⟩
  intro i
  by_cases hi : i.val < n
  · simpa [pad, hi] using hr.2.2.2.2.2.2 (⟨i.val, hi⟩ : Fin n)
  · simp [pad, hi]

/-- The geometric forcing property persists in larger dimensions. -/
theorem forces_mono {n m : ℕ} (h : n ≤ m) (hn : Forces n) : Forces m := by
  intro χ hs
  apply (monoPlane_iff_monoRect hs).mpr
  have hs' : SymColor (fun a b => χ (pad h a) (pad h b)) := fun a b => hs _ _
  have hr := (monoPlane_iff_monoRect hs').mp (hn _ hs')
  obtain ⟨a,b,c,d,hab,hm⟩ := hr
  exact ⟨pad h a, pad h b, pad h c, pad h d, pad_rect h hab, hm⟩

theorem tower_strict (k : ℕ) : StrictMono (tower k) := by
  induction k with
  | zero =>
    intro a b hab
    exact hab
  | succ k ih =>
    intro a b hab
    change 2 ^ tower k a < 2 ^ tower k b
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (ih hab)

theorem tower_comp (k l b : ℕ) : tower k (tower l b) = tower (k+l) b := by
  induction k with
  | zero => simp only [Nat.zero_add, tower]
  | succ k ih =>
    rw [Nat.succ_add]
    change 2 ^ tower k (tower l b) = 2 ^ tower (k+l) b
    rw [ih]

theorem tower16_above : tower 3 36249 < tower 16 1 := by
  have h : 36249 < tower 4 1 := by
    change 36249 < 65536
    decide
  have hh := tower_strict 3 h
  rw [tower_comp] at hh
  have hm : Monotone (fun k => tower k 1) := by
    apply monotone_nat_of_le_succ
    intro k
    change tower k 1 ≤ 2 ^ tower k 1
    exact Nat.le_of_lt Nat.lt_two_pow_self
  exact hh.trans_le (hm (by decide : 3+4 ≤ 16))

end GrahamR.GeometricInterface
