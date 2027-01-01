import GrahamR.GridBudget

namespace GrahamR
open scoped BigOperators
set_option maxHeartbeats 4000000

/-- Expand the multiplicity of each row in an arbitrary finite budget. -/
def RowIndex (rs : List BudgetRow) :=
  (i : Fin rs.length) × Fin (rs.get i).m

instance (rs : List BudgetRow) : Fintype (RowIndex rs) :=
  inferInstanceAs (Fintype ((i : Fin rs.length) × Fin (rs.get i).m))

def rowOf (rs : List BudgetRow) (i : RowIndex rs) : BudgetRow := rs.get i.1

theorem rowIndex_cost (rs : List BudgetRow) :
    (∑ i : RowIndex rs, (rowOf rs i).c) = (rs.map fun r => r.m * r.c).sum := by
  classical
  change (∑ i : (j : Fin rs.length) × Fin (rs.get j).m, (rs.get i.1).c) = _
  rw [Fintype.sum_sigma]
  have hh (i : Fin rs.length) :
      (∑ _j : Fin (rs.get i).m, (rs.get i).c) = (rs.get i).m * (rs.get i).c := by simp
  simp_rw [hh]
  exact sum_list_get rs (fun r => r.m * r.c)

end GrahamR
