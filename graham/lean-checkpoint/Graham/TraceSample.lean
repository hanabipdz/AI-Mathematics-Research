import Graham.Data.Rep1775
namespace Graham
instance : Inhabited Cover := ⟨⟨false,0,0,[],[],0,[]⟩⟩
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rep1775_sample_in_range :
    1 < rep1775.covers.length ∧ 32 < (rep1775.covers.getD 1 default).traces.length := by
  native_decide

-- One concrete trace, checked against its actual augmented CNF.
theorem rep1775_trace_1_32 :
    replay (rep1775.nVars + 2 * ((rep1775.covers.getD 1 default).labels.getD 32 []).length + 1)
      (augmented rep1775 (rep1775.covers.getD 1 default) 32)
      (parseTrace ((rep1775.covers.getD 1 default).traces.getD 32 "")) = true := by
  native_decide
end Graham
