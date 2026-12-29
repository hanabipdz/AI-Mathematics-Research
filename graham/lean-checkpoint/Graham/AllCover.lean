import Graham.Data.Bases
import Graham.CoverData.Rep1130
import Graham.CoverData.Rep1146
import Graham.CoverData.Rep1240
import Graham.CoverData.Rep1241
import Graham.CoverData.Rep1273
import Graham.CoverData.Rep1424
import Graham.CoverData.Rep1430
import Graham.CoverData.Rep1488
import Graham.CoverData.Rep1489
import Graham.CoverData.Rep1494
import Graham.CoverData.Rep1055
import Graham.CoverData.Rep1087
import Graham.CoverData.Rep1114
import Graham.CoverData.Rep1115
import Graham.CoverData.Rep1567
import Graham.CoverData.Rep1581
import Graham.CoverData.Rep1135
import Graham.CoverData.Rep1147
import Graham.CoverData.Rep1215
import Graham.CoverData.Rep1257
import Graham.CoverData.Rep1259
import Graham.CoverData.Rep1363
import Graham.CoverData.Rep1822
import Graham.CoverData.Rep1371
import Graham.CoverData.Rep1391
import Graham.CoverData.Rep1844
import Graham.CoverData.Rep1725
import Graham.CoverData.Rep1276
import Graham.CoverData.Rep1399
import Graham.CoverData.Rep1407
import Graham.CoverData.Rep1428
import Graham.CoverData.Rep1436
import Graham.CoverData.Rep1641
import Graham.CoverData.Rep1645
import Graham.CoverData.Rep1647
import Graham.CoverData.Rep1940
import Graham.CoverData.Rep1900
import Graham.CoverData.Rep1766
import Graham.CoverData.Rep1495
import Graham.CoverData.Rep1941
import Graham.CoverData.Rep1902
import Graham.CoverData.Rep1775

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all_cover_proved : ∀ b ∈ allBases, ∀ c ∈ b.covers, CoverCorrect b c := by
  intro b hb
  simp only [allBases, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro c hc; exact coverCorrect_of_search coverValid1130 hc
  · intro c hc; exact coverCorrect_of_search coverValid1146 hc
  · intro c hc; exact coverCorrect_of_search coverValid1240 hc
  · intro c hc; exact coverCorrect_of_search coverValid1241 hc
  · intro c hc; exact coverCorrect_of_search coverValid1273 hc
  · intro c hc; exact coverCorrect_of_search coverValid1424 hc
  · intro c hc; exact coverCorrect_of_search coverValid1430 hc
  · intro c hc; exact coverCorrect_of_search coverValid1488 hc
  · intro c hc; exact coverCorrect_of_search coverValid1489 hc
  · intro c hc; exact coverCorrect_of_search coverValid1494 hc
  · intro c hc; exact coverCorrect_of_search coverValid1055 hc
  · intro c hc; exact coverCorrect_of_search coverValid1087 hc
  · intro c hc; exact coverCorrect_of_search coverValid1114 hc
  · intro c hc; exact coverCorrect_of_search coverValid1115 hc
  · intro c hc; exact coverCorrect_of_search coverValid1567 hc
  · intro c hc; exact coverCorrect_of_search coverValid1581 hc
  · intro c hc; exact coverCorrect_of_search coverValid1135 hc
  · intro c hc; exact coverCorrect_of_search coverValid1147 hc
  · intro c hc; exact coverCorrect_of_search coverValid1215 hc
  · intro c hc; exact coverCorrect_of_search coverValid1257 hc
  · intro c hc; exact coverCorrect_of_search coverValid1259 hc
  · intro c hc; exact coverCorrect_of_search coverValid1363 hc
  · intro c hc; exact coverCorrect_of_search coverValid1822 hc
  · intro c hc; exact coverCorrect_of_search coverValid1371 hc
  · intro c hc; exact coverCorrect_of_search coverValid1391 hc
  · intro c hc; exact coverCorrect_of_search coverValid1844 hc
  · intro c hc; exact coverCorrect_of_search coverValid1725 hc
  · intro c hc; exact coverCorrect_of_search coverValid1276 hc
  · intro c hc; exact coverCorrect_of_search coverValid1399 hc
  · intro c hc; exact coverCorrect_of_search coverValid1407 hc
  · intro c hc; exact coverCorrect_of_search coverValid1428 hc
  · intro c hc; exact coverCorrect_of_search coverValid1436 hc
  · intro c hc; exact coverCorrect_of_search coverValid1641 hc
  · intro c hc; exact coverCorrect_of_search coverValid1645 hc
  · intro c hc; exact coverCorrect_of_search coverValid1647 hc
  · intro c hc; exact coverCorrect_of_search coverValid1940 hc
  · intro c hc; exact coverCorrect_of_search coverValid1900 hc
  · intro c hc; exact coverCorrect_of_search coverValid1766 hc
  · intro c hc; exact coverCorrect_of_search coverValid1495 hc
  · intro c hc; exact coverCorrect_of_search coverValid1941 hc
  · intro c hc; exact coverCorrect_of_search coverValid1902 hc
  · intro c hc; exact coverCorrect_of_search coverValid1775 hc
end Graham
