import GrahamR.ParallelFinite
import GrahamR.ParallelDecode
import GrahamR.ParallelTraceData

namespace GrahamR.ParallelFinite
open Graham
open Std.Tactic.BVDecide
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- The LRAT certificate is checked by Lean's verified checker. -/
theorem trace_checked :
    LRAT.check (decodeTrace packedTrace traceCount 3546) formula = true := by
  native_decide

theorem formula_unsat : Unsat formula := by
  have hu := LRAT.check_sound (decodeTrace packedTrace traceCount 3546) formula trace_checked
  intro σ hs
  have ht : Std.Sat.CNF.Sat σ formula := by
    change Std.Sat.CNF.eval σ formula = true
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨l,hl,he⟩ := hs c hc
    apply List.any_eq_true.mpr
    exact ⟨l,hl,by simpa [litTrue] using he⟩
  have hf := hu σ
  exact Bool.noConfusion (hf.symm.trans ht)

end GrahamR.ParallelFinite
