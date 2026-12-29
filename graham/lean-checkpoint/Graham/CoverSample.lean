import Graham.CoverSearch
import Graham.Data.Rep1775
namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem coverSample_search : coverSearch rep1775 (rules4 rep1775.g) 27 emptyProfile = true := by
  native_decide
end Graham
