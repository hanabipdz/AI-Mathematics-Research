import Mathlib.Data.Nat.Init

namespace GrahamTowerFacts
variable (t : ℕ → ℕ → ℕ)
variable (hz : ∀ n, t 0 n = n) (hs : ∀ k n, t (k+1) n = 2 ^ t k n)
include hz hs

theorem add (a b n : ℕ) : t (a+b) n = t a (t b n) := by
  induction a with
  | zero => simpa only [Nat.zero_add] using (hz (t b n)).symm
  | succ a ih =>
    calc
      t (a+1+b) n = 2 ^ t (a+b) n := by
        simpa only [Nat.succ_add, Nat.succ_eq_add_one] using hs (a+b) n
      _ = 2 ^ t a (t b n) := congrArg (fun x : ℕ => 2^x) ih
      _ = t (a+1) (t b n) := (hs a _).symm

theorem le (k n : ℕ) : n ≤ t k n := by
  induction k with
  | zero => exact Nat.le_of_eq (hz n).symm
  | succ k ih =>
    calc
      n ≤ t k n := ih
      _ ≤ t (k+1) n := by rw [hs]; exact Nat.le_of_lt Nat.lt_two_pow_self

theorem strict (k : ℕ) : ∀ {a b : ℕ}, a < b → t k a < t k b := by
  induction k with
  | zero => intro a b h; simpa only [hz] using h
  | succ k ih =>
    intro a b h
    rw [hs, hs]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (ih h)

theorem small : 34952 < t 4 1 := by
  simp only [hs, hz]
  decide

theorem comparison : t 3 34952 < t 16 1 := by
  have h : 34952 < t 13 1 := by
    calc
      34952 < t 4 1 := small t hz hs
      _ ≤ t 9 (t 4 1) := le t hz hs 9 _
      _ = t 13 1 := (add t hz hs 9 4 1).symm
  calc
    t 3 34952 < t 3 (t 13 1) := strict t hz hs 3 h
    _ = t 16 1 := (add t hz hs 3 13 1).symm

#print axioms comparison
end GrahamTowerFacts
