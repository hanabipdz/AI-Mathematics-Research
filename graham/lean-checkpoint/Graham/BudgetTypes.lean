import Graham.RUP

namespace Graham

inductive Mode where
  | A | B | AB
  deriving DecidableEq, Repr, Inhabited

structure BudgetRow where
  t : ℕ
  D : ℕ
  multiplicity : ℕ
  b : ℕ
  r : ℕ
  deriving DecidableEq, Repr, Inhabited

structure RawBase where
  code : ℕ
  representative : ℕ
  mask : ℕ
  deriving DecidableEq, Repr, Inhabited

def BudgetRow.cost (r : BudgetRow) : ℕ :=
  (r.t-1) * 2^(60-r.b) + r.r

def budgetP : ℕ := 17472
def budgetScale : ℕ := 2^60
def exceptional : ℕ := 72 * 2^18
def budgetW : ℕ := 1147933650892360464

def rowArithmetic (r : BudgetRow) : Prop :=
  0 < r.t ∧ 0 < r.D ∧ 0 < r.multiplicity ∧
  1 ≤ r.b ∧ r.b ≤ 60 ∧ r.b < budgetP ∧
  2^(60*r.t) * r.D^(r.t.choose 2) ≤ r.r^r.t * 2^(budgetP-r.b)

instance (r : BudgetRow) : Decidable (rowArithmetic r) := by
  unfold rowArithmetic
  infer_instance

end Graham
