import GrahamR.Geometry
import GrahamR.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GrahamR

/-- A deliberately generous bit count for a table with j stable blocks.
    The diagonal-prefix part retains all oriented block codes. -/
def tableBits (j N : ℕ) : ℕ := 13^j * (N.choose 2 + N)

def blockLen (j x : ℕ) : ℕ := 3 * tableBits j (2^x) + 2

def firstDim (p : ℕ) : ℕ := p + blockLen 2 p

def secondDim (p : ℕ) : ℕ := firstDim p + blockLen 1 (firstDim p)

def dimension (p : ℕ) : ℕ := secondDim p + blockLen 0 (secondDim p)

theorem twice_choose_le (n : ℕ) : 2 * n.choose 2 ≤ n * (n-1) := by
  rw [Nat.choose_two_right]
  simpa [Nat.mul_comm] using (Nat.div_mul_le_self (n*(n-1)) 2)

theorem twice_tableBits_le (j n : ℕ) :
    2 * tableBits j n ≤ 13^j * (n^2+n) := by
  unfold tableBits
  have h := twice_choose_le n
  have h' : n*(n-1) + n = n^2 := by
    cases n with
    | zero => decide
    | succ n => simp; ring
  have hh : 2 * (n.choose 2 + n) ≤ n^2+n := by omega
  calc
    _ = 13^j * (2*(n.choose 2+n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

theorem pow_even_add (x k : ℕ) : 2^(2*x+k) = 2^k * (2^x)^2 := by
  rw [pow_add, show 2*x=x*2 by omega, pow_mul]
  ring

theorem blockLen_bound (j x : ℕ) :
    2 * blockLen j x ≤ 3 * 13^j * ((2^x)^2+2^x) + 4 := by
  have h := twice_tableBits_le j (2^x)
  unfold blockLen
  calc
    _ = 3 * (2 * tableBits j (2^x)) + 4 := by ring
    _ ≤ 3 * (13^j * ((2^x)^2+2^x)) + 4 := by omega
    _ = _ := by ring

theorem large_power (x : ℕ) (hx : 10 ≤ x) : 1024 ≤ 2^x := by
  have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hx
  norm_num at h ⊢
  exact h

theorem first_bound (p : ℕ) (hp : 10 ≤ p) :
    2 * firstDim p + 6 ≤ 2^(2*p+9) := by
  have h := blockLen_bound 2 p
  have hq := large_power p hp
  have hpq := Nat.lt_two_pow_self (n := p)
  have hh := Nat.mul_le_mul_right (2^p) hq
  rw [pow_even_add]
  unfold firstDim
  norm_num at h ⊢
  nlinarith

theorem second_bound (p : ℕ) (hp : 10 ≤ p) :
    2 * secondDim p + 1 ≤ 2^(2*firstDim p+6) := by
  have ha : 10 ≤ firstDim p := by unfold firstDim; omega
  have h := blockLen_bound 1 (firstDim p)
  have hq := large_power (firstDim p) ha
  have hpq := Nat.lt_two_pow_self (n := firstDim p)
  have hh := Nat.mul_le_mul_right (2^(firstDim p)) hq
  rw [pow_even_add]
  unfold secondDim
  norm_num at h ⊢
  nlinarith

theorem dimension_bound (p : ℕ) (hp : 10 ≤ p) :
    dimension p < 2^(2*secondDim p+1) := by
  have hb : 10 ≤ secondDim p := by
    unfold secondDim firstDim
    omega
  have h := blockLen_bound 0 (secondDim p)
  have hq := large_power (secondDim p) hb
  have hpq := Nat.lt_two_pow_self (n := secondDim p)
  have hh := Nat.mul_le_mul_right (2^(secondDim p)) hq
  rw [pow_even_add]
  unfold dimension
  norm_num at h ⊢
  nlinarith

/-- The conservative table sizes still give the same triple-tower parameter. -/
theorem dimension_lt_tower (p : ℕ) (hp : 10 ≤ p) :
    dimension p < tower 3 (2*p+9) := by
  have h₁ := first_bound p hp
  have h₂ := second_bound p hp
  have h₃ := dimension_bound p hp
  have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h₁
  have hh' := h₂.trans hh
  have hh'' := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh'
  exact h₃.trans_le hh''

theorem dimension_8000 : dimension 8000 < tower 3 16009 :=
  dimension_lt_tower 8000 (by decide)

/-- Once the geometric and capacity reduction is supplied, the strict bound follows. -/
theorem nstar_of_forces (h : Forces (dimension 8000)) : Nstar < tower 3 16009 := by
  have hh : Nstar ≤ dimension 8000 := Nat.sInf_le h
  exact hh.trans_lt dimension_8000

end GrahamR
