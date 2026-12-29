import Graham.AxisData
namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def sampleRaw : RawBase := rawBases.head!
theorem axis_sample : AxisChecks sampleRaw.representative
    (representativeMask sampleRaw.representative) (1024+sampleRaw.code/8)
    sampleRaw.mask (rawAxes sampleRaw.code) := by native_decide
end Graham
