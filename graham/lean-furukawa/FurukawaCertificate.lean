import Graham.FurukawaSeedCNF

namespace GrahamFurukawa
open Graham
open Std.Tactic.BVDecide

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def seedTrace : String := include_str "SeedSorted.lrat"

theorem seed_checked : LRAT.check (lratActions seedTrace) seedFormula = true := by
  native_decide

theorem vectorSeed_proved : VectorSeed :=
  vectorSeed_of_unsat (unsat_of_lrat seed_checked)

theorem parallelSeed_proved : ParallelSeed :=
  parallelSeed_iff_vectorSeed.mpr vectorSeed_proved

end GrahamFurukawa

#print axioms GrahamFurukawa.parallelSeed_proved
