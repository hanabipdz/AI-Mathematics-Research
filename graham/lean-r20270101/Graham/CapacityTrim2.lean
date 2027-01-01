import Graham.CapacityTrimData

namespace Graham
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem capacity_trim_replay_2 :
    replay 200 (subCNF (augmented capacityBase capacityCover 2)
      (capacityTrimIndices.getD 2 [])) (parseTrace (capacityTrimTraces.getD 2 "")) = true := by
  native_decide

end Graham
