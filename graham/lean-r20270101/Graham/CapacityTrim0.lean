import Graham.CapacityTrimData

namespace Graham
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem capacity_trim_replay_0 :
    replay 200 (subCNF (augmented capacityBase capacityCover 0)
      (capacityTrimIndices.getD 0 [])) (parseTrace (capacityTrimTraces.getD 0 "")) = true := by
  native_decide

end Graham
