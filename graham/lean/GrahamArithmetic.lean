import Mathlib

/-! Arithmetic audit for the Graham geometric Ramsey candidate bound. -/
namespace Graham

/-- Iterated exponentiation `E_0(x)=x`, `E_{i+1}(x)=2^{E_i(x)}`. -/
def E : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => 2 ^ E k x

/-- Power tower of twos `tower2 m = 2↑↑m` (with `tower2 0 = 1`). -/
def tower2 : Nat → Nat
  | 0 => 1
  | m + 1 => 2 ^ tower2 m

theorem E_succ_eq (k x : Nat) : E (k + 1) x = E k (2 ^ x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change 2 ^ E (k + 1) x = 2 ^ E k (2 ^ x)
    rw [ih x]

theorem E_tower2 (k m : Nat) : E k (tower2 m) = tower2 (k + m) := by
  induction k generalizing m with
  | zero => simp [E]
  | succ k ih =>
    change 2 ^ E k (tower2 m) = tower2 (k + 1 + m)
    rw [ih m]
    have h : k + 1 + m = (k + m) + 1 := by omega
    rw [h]
    rfl

theorem tower2_four : tower2 4 = 65536 := by native_decide

theorem E_mono (k : Nat) : Monotone (E k) := by
  induction k with
  | zero => intro x y h; exact h
  | succ k ih =>
    intro x y h
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (ih h)

theorem E_strictMono (k : Nat) (hk : 1 ≤ k) : StrictMono (E k) := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      intro x y h
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) h
    | succ k ih =>
      intro x y h
      change 2 ^ E (k + 1) x < 2 ^ E (k + 1) y
      exact Nat.pow_lt_pow_right (by decide : 1 < 2)
        (ih (by omega) h)

theorem E4_65536_eq_tower2_8 :
    E 4 65536 = tower2 8 := by
  rw [← tower2_four, E_tower2]

theorem E4_126_lt_E4_65536 : E 4 126 < E 4 65536 := by
  apply E_strictMono 4 (by decide)
  decide

theorem tower2_7_lt_E4_126 : tower2 7 < E 4 126 := by
  have ht : tower2 7 = E 3 (tower2 4) := by
    rw [E_tower2]
  have heq : E 4 126 = E 3 (2 ^ 126) := by
    rw [E_succ_eq]
  rw [ht, heq]
  apply E_strictMono 3 (by decide)
  rw [tower2_four]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 16 < 126)

/-- The numerical ingredients of the four-tail-block bound. -/
def M : Nat := 21017281
def A2 : Nat := 53031936
def A3 : Nat := 14355927801094910973468256

/-- The record count `U` from Section 3. -/
def Urecord : Nat :=
  2 ^ 40 * M + A2 * (M * (M - 1) / 2) + A3 * (M * (M - 1) * (M - 2) / 6)

theorem Urecord_eq :
    Urecord = 22213119113579616226996098225653579489358550016 := by
  native_decide

theorem Urecord_lt_two_pow_154 : Urecord < 2 ^ 154 := by
  native_decide

theorem four_tail_prefix_179 : (25 : Nat) + 154 = 179 := by decide

/-- The numerical ingredients of the three-tail-block bound. -/
def dmax : Nat := 297253
def Hmax : Nat := 5157127884
def Kbound : Nat := 1427936511289224

theorem dmax_mul_Hmax_gt_K : Kbound < dmax * Hmax := by
  native_decide

def aParam : Nat := 3 * dmax
def TParam : Nat := (3 * Kbound) / 2 + 1
def SParam : Nat := 2 ^ 13 * (TParam - 1) + 1
def bParam : Nat := 64
def JParam : Nat := 13 + TParam * bParam + 19 * (TParam * (TParam - 1) / 2)
def hParam : Nat := JParam + 20
def cParam : Nat :=
  JParam + hParam * aParam + 19 * TParam * (aParam * (aParam - 1) / 2) + 1
def pThree : Nat := bParam + hParam + cParam

theorem bParam_spec : 2 ^ 63 < SParam ∧ SParam ≤ 2 ^ 64 := by
  decide

theorem dmax_bitlen : 2 ^ 18 ≤ dmax ∧ dmax < 2 ^ 19 := by decide
theorem aParam_bitlen : 2 ^ 19 ≤ aParam ∧ aParam < 2 ^ 20 := by decide

theorem pThree_eq :
    pThree = 38866228119536219463555908918977295783 := by
  native_decide

theorem two_pThree_add_six_eq :
    2 * pThree + 6 = 77732456239072438927111817837954591572 := by
  native_decide

theorem two_pThree_add_six_lt :
    2 * pThree + 6 < 2 ^ 126 := by
  native_decide

/-- The four-tail/three-tail recurrence from Section 3. -/
def recNext (p t i s : Nat) : Nat :=
  s + 1 + (3 ^ (t - i) * (2 ^ (p + s)) ^ 2 - 2 ^ (p + s)) / 2

def recS (p t : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => recNext p t (i + 1) (recS p t i)

def Zval (p t i : Nat) : Nat := 2 * (p + recS p t i) + 6

private theorem s_add_one_le_two_pow : ∀ s : Nat, s + 1 ≤ 2 ^ s
  | 0 => by decide
  | s + 1 => by
    have ih := s_add_one_le_two_pow s
    have hpos : 0 < 2 ^ s := by positivity
    calc s + 1 + 1 ≤ 2 ^ s + 2 ^ s := by omega
      _ = 2 ^ s * 2 := by ring
      _ = 2 ^ (s + 1) := by rw [Nat.pow_succ]

private theorem eq_pow_sq (x : Nat) : (2 ^ x) ^ 2 = 2 ^ (2 * x) := by
  rw [← Nat.pow_mul]
  congr 1
  ring

private theorem two_pow_2a4 (p s : Nat) :
    2 ^ (2 * (p + s) + 4) = 16 * (2 ^ (p + s)) ^ 2 := by
  rw [eq_pow_sq]
  have h : 2 * (p + s) + 4 = 4 + 2 * (p + s) := by omega
  rw [h, Nat.pow_add]

private theorem recNext_le_exp (p t i s : Nat)
    (ht : t ≤ 4) (hi : 1 ≤ i) :
    recNext p t i s ≤ 2 ^ (2 * (p + s) + 4) := by
  let q := 2 ^ (p + s)
  have hqpos : 0 < q := by positivity
  have hq1 : 1 ≤ q := hqpos
  have hm : t - i ≤ 3 := by omega
  have h3 : 3 ^ (t - i) ≤ 27 := by
    calc 3 ^ (t - i) ≤ 3 ^ 3 := Nat.pow_le_pow_right (by decide : 0 < 3) hm
      _ = 27 := by decide
  have hsmall : s + 1 ≤ q := by
    have hs := s_add_one_le_two_pow s
    have hp : 2 ^ s ≤ q := by
      dsimp [q]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hq_le_sq : q ≤ q ^ 2 := by
    calc q = 1 * q := by ring
      _ ≤ q * q := Nat.mul_le_mul_right q hq1
      _ = q ^ 2 := by ring
  have hsub : 3 ^ (t - i) * q ^ 2 - q ≤ 28 * q ^ 2 := by
    have hle : 3 ^ (t - i) * q ^ 2 ≤ 27 * q ^ 2 := by
      exact Nat.mul_le_mul_right (q ^ 2) h3
    have hq2 : q ≤ q ^ 2 := hq_le_sq
    omega
  have hdiv : (3 ^ (t - i) * q ^ 2 - q) / 2 ≤ 14 * q ^ 2 := by
    apply Nat.div_le_of_le_mul
    omega
  have hqpow : q ≤ 2 * q ^ 2 := by omega
  have hmain : s + 1 + (3 ^ (t - i) * q ^ 2 - q) / 2 ≤ 16 * q ^ 2 := by
    omega
  rw [two_pow_2a4]
  dsimp [recNext, q] at *
  omega

theorem recS_succ_bound (p t : Nat) (ht : t ≤ 4) (i : Nat) :
    recS p t (i + 1) ≤ 2 ^ (2 * (p + recS p t i) + 4) := by
  change recNext p t (i + 1) (recS p t i) ≤ _
  exact recNext_le_exp p t (i + 1) (recS p t i) ht (by omega)

theorem Zval_step (p t i : Nat) (ht : t ≤ 4)
    (hp : 2 * p + 6 ≤ 2 ^ (Zval p t i - 1)) :
    Zval p t (i + 1) ≤ 2 ^ Zval p t i := by
  unfold Zval at *
  have hb := recS_succ_bound p t ht i
  have hzi : 2 * (p + recS p t i) + 6 = Zval p t i := rfl
  have hz2 : 2 ≤ 2 * (p + recS p t i) + 6 := by omega
  have hexp : 2 * (p + recS p t i) + 4 = (2 * (p + recS p t i) + 6) - 2 := by omega
  have hmul : 2 * recS p t (i + 1) ≤ 2 ^ (2 * (p + recS p t i) + 6 - 1) := by
    have h2 : 2 * recS p t (i + 1) ≤ 2 * 2 ^ (2 * (p + recS p t i) + 4) := by omega
    calc 2 * recS p t (i + 1) ≤ 2 * 2 ^ (2 * (p + recS p t i) + 4) := h2
      _ = 2 ^ (2 * (p + recS p t i) + 4 + 1) := by rw [Nat.pow_succ]; ring
      _ = 2 ^ (2 * (p + recS p t i) + 6 - 1) := by
        congr 1
  have hfin : 2 * (p + recS p t (i + 1)) + 6
      ≤ 2 ^ (2 * (p + recS p t i) + 6) := by
    have hpow1 : 2 ^ (2 * (p + recS p t i) + 6)
        = 2 * 2 ^ (2 * (p + recS p t i) + 6 - 1) := by
      calc 2 ^ (2 * (p + recS p t i) + 6)
          = 2 ^ ((2 * (p + recS p t i) + 6 - 1) + 1) := by
            congr 1
        _ = 2 * 2 ^ (2 * (p + recS p t i) + 6 - 1) := by
            rw [Nat.pow_succ']
    rw [hpow1]
    omega
  exact hfin

theorem Zval_le_E (p t : Nat) (ht : t ≤ 4) :
    ∀ i : Nat,
      (∀ j < i, 2 * p + 6 ≤ 2 ^ (Zval p t j - 1)) →
      Zval p t i ≤ E i (Zval p t 0) := by
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ i ih =>
    intro hbase
    have hstep := Zval_step p t i ht (hbase i (by omega))
    have hprev := ih (fun j hj => hbase j (by omega))
    calc Zval p t (i + 1) ≤ 2 ^ Zval p t i := hstep
      _ ≤ 2 ^ E i (Zval p t 0) := Nat.pow_le_pow_right (by decide) hprev
      _ = E (i + 1) (Zval p t 0) := rfl

theorem fourTail_arithmetic_bound :
    Zval 179 4 4 ≤ E 4 364 := by
  have h := Zval_le_E 179 4 (by decide)
  apply h
  intro j hj
  have hz : Zval 179 4 0 ≤ Zval 179 4 j := by
    simp only [Zval, recS]
    have := Nat.zero_le (recS 179 4 j)
    omega
  have hz0 : Zval 179 4 0 = 364 := by
    simp [Zval, recS]
  have hpow : 363 ≤ Zval 179 4 j - 1 := by omega
  have h364 : (364 : Nat) ≤ 2 ^ 363 := by
    have h9 : (364 : Nat) ≤ 2 ^ 9 := by norm_num
    exact le_trans h9 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  exact le_trans h364 (Nat.pow_le_pow_right (by decide : 0 < 2) hpow)

theorem threeTail_arithmetic_bound :
    Zval pThree 3 3 ≤ E 3 (2 * pThree + 6) := by
  have h := Zval_le_E pThree 3 (by decide)
  have hbound : Zval pThree 3 3 ≤ E 3 (Zval pThree 3 0) := by
    apply h
    intro j hj
    have hZ : 2 * pThree + 5 ≤ Zval pThree 3 j - 1 := by
      unfold Zval
      have : 0 ≤ recS pThree 3 j := Nat.zero_le _
      omega
    have h126 : 126 ≤ 2 * pThree + 5 := by
      have := two_pThree_add_six_eq
      omega
    have hpow : 2 ^ 126 ≤ 2 ^ (Zval pThree 3 j - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hlt := two_pThree_add_six_lt
    omega
  have hz0 : Zval pThree 3 0 = 2 * pThree + 6 := by
    simp [Zval, recS]
  simpa [hz0] using hbound

theorem threeTail_arithmetic_lt :
    Zval pThree 3 3 < E 4 126 := by
  have hb := threeTail_arithmetic_bound
  have hlt := two_pThree_add_six_lt
  have hmono : E 3 (2 * pThree + 6) < E 3 (2 ^ 126) :=
    E_strictMono 3 (by decide) hlt
  have heq : E 3 (2 ^ 126) = E 4 126 := (E_succ_eq 3 126).symm
  calc Zval pThree 3 3 ≤ E 3 (2 * pThree + 6) := hb
    _ < E 3 (2 ^ 126) := hmono
    _ = E 4 126 := heq

end Graham
