import Graham.CapacityTrimData

namespace Graham
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem capacity_trim_replay_1 :
    replay 200 (subCNF (augmented capacityBase capacityCover 1)
      (capacityTrimIndices.getD 1 [])) (parseTrace (capacityTrimTraces.getD 1 "")) = true := by
  native_decide

end Graham
