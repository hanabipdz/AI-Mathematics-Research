import Graham.CoverEarlyPilot
import Graham.CoverFastData.B00
import Graham.CoverFastData.B01
import Graham.CoverFastData.B02
import Graham.CoverFastData.B03
import Graham.CoverFastData.B04
import Graham.CoverFastData.B05
import Graham.CoverFastData.B06
import Graham.CoverFastData.B07
import Graham.CoverFastData.B08
import Graham.CoverFastData.B09
import Graham.CoverFastData.B10
import Graham.Data.Bases

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all_cover_proved : ∀ b ∈ allBases, ∀ c ∈ b.covers, CoverCorrect b c := by
  intro b hb
  simp only [allBases, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro c hc; exact coverCorrect_of_early earlyValid1130 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1146 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1240 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1241 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1273 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1424 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1430 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1488 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1489 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1494 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1055 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1087 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1114 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1115 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1567 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1581 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1135 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1147 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1215 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1257 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1259 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1363 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1822 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1371 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1391 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1844 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1725 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1276 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1399 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1407 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1428 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1436 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1641 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1645 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1647 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1940 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1900 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1766 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1495 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1941 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1902 hc
  · intro c hc; exact coverCorrect_of_early earlyValid1775 hc
end Graham
