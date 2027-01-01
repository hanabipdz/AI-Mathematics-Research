import Graham.CapacityCoverRUP
import Graham.CapacityTrim0
import Graham.CapacityTrim1
import Graham.CapacityTrim2
import Graham.CapacityTrim3

namespace Graham
set_option maxRecDepth 1000000

theorem capacity_noDouble_trim (j : Fin 4) : NoDouble capacityBase capacityCover j.val := by
  fin_cases j
  · exact noDouble_of_sub_replay capacity_corresponds _ _
      (capacity_trim_indices_valid 0) capacity_trim_replay_0
  · exact noDouble_of_sub_replay capacity_corresponds _ _
      (capacity_trim_indices_valid 1) capacity_trim_replay_1
  · exact noDouble_of_sub_replay capacity_corresponds _ _
      (capacity_trim_indices_valid 2) capacity_trim_replay_2
  · exact noDouble_of_sub_replay capacity_corresponds _ _
      (capacity_trim_indices_valid 3) capacity_trim_replay_3

/-- The local capacity for the concrete code 1902 and colour true. -/
theorem capacity_final_bound : LocalBound capacityBase true 4 := by
  apply localBound_of_noDouble capacity_cover_correct_rup
  intro j
  exact capacity_noDouble_trim j

end Graham
