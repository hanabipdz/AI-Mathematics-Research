import GrahamModelData

/-! Lean verification of the reconstructed satisfiable two-tail-block CNF. -/
namespace Graham
namespace Model

/-- Truth of a literal under a Boolean assignment (variables are `1`-based). -/
def litTrue (a : List Bool) (lit : Int) : Bool :=
  if 0 < lit then a.getD (lit.toNat - 1) false
  else !(a.getD ((-lit).toNat - 1) false)

/-- Satisfaction of a clause by a Boolean assignment. -/
def clauseSat (a : List Bool) (cl : List Int) : Bool :=
  cl.any (litTrue a)

/-- All clauses of the reconstructed two-tail-block CNF are satisfied. -/
def twoTailModelSat : Bool :=
  twoTailClauses.all (clauseSat twoTailAssignment)

theorem twoTailModelSat_true : twoTailModelSat = true := by
  native_decide

theorem twoTailClauseCount : twoTailClauses.length = 5615 := by
  native_decide

theorem twoTailVariableCount : twoTailAssignment.length = 697 := by
  native_decide

end Model
end Graham
