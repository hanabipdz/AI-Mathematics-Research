import Graham.AxisData
import Graham.Data.Bases
import Graham.RawExhaustive

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Graham

theorem representativeMask_correct :
    ∀ b ∈ allBases, representativeMask b.g = b.compareMask := by
  native_decide

theorem rawAxes_correct :
    ∀ a ∈ rawBases, AxisChecks a.representative (representativeMask a.representative)
      (1024+a.code/8) a.mask (rawAxes a.code) := by
  native_decide

end Graham
