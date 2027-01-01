import Graham.CapacityTrimData

namespace Graham
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem capacity_trim_replay_3 :
    replay 200 (subCNF (augmented capacityBase capacityCover 3)
      (capacityTrimIndices.getD 3 [])) (parseTrace (capacityTrimTraces.getD 3 "")) = true := by
  native_decide

end Graham
