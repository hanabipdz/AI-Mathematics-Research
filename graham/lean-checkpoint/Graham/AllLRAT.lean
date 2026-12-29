import Graham.Data.Bases
import Graham.LRATData.Rep1130
import Graham.LRATData.Rep1146
import Graham.LRATData.Rep1240
import Graham.LRATData.Rep1241
import Graham.LRATData.Rep1273
import Graham.LRATData.Rep1424
import Graham.LRATData.Rep1430
import Graham.LRATData.Rep1488
import Graham.LRATData.Rep1489
import Graham.LRATData.Rep1494
import Graham.LRATData.Rep1055
import Graham.LRATData.Rep1087
import Graham.LRATData.Rep1114
import Graham.LRATData.Rep1115
import Graham.LRATData.Rep1567
import Graham.LRATData.Rep1581
import Graham.LRATData.Rep1135
import Graham.LRATData.Rep1147
import Graham.LRATData.Rep1215
import Graham.LRATData.Rep1257
import Graham.LRATData.Rep1259
import Graham.LRATData.Rep1363
import Graham.LRATData.Rep1822
import Graham.LRATData.Rep1371
import Graham.LRATData.Rep1391
import Graham.LRATData.Rep1844
import Graham.LRATData.Rep1725
import Graham.LRATData.Rep1276
import Graham.LRATData.Rep1399
import Graham.LRATData.Rep1407
import Graham.LRATData.Rep1428
import Graham.LRATData.Rep1436
import Graham.LRATData.Rep1641
import Graham.LRATData.Rep1645
import Graham.LRATData.Rep1647
import Graham.LRATData.Rep1940
import Graham.LRATData.Rep1900
import Graham.LRATData.Rep1766
import Graham.LRATData.Rep1495
import Graham.LRATData.Rep1941
import Graham.LRATData.Rep1902
import Graham.LRATData.Rep1775

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all_lrat_proved : ∀ b ∈ allBases, ∃ ts, LRATValid b ts := by
  intro b hb
  simp only [allBases, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨lratTexts1130, lratValid1130⟩
  · exact ⟨lratTexts1146, lratValid1146⟩
  · exact ⟨lratTexts1240, lratValid1240⟩
  · exact ⟨lratTexts1241, lratValid1241⟩
  · exact ⟨lratTexts1273, lratValid1273⟩
  · exact ⟨lratTexts1424, lratValid1424⟩
  · exact ⟨lratTexts1430, lratValid1430⟩
  · exact ⟨lratTexts1488, lratValid1488⟩
  · exact ⟨lratTexts1489, lratValid1489⟩
  · exact ⟨lratTexts1494, lratValid1494⟩
  · exact ⟨lratTexts1055, lratValid1055⟩
  · exact ⟨lratTexts1087, lratValid1087⟩
  · exact ⟨lratTexts1114, lratValid1114⟩
  · exact ⟨lratTexts1115, lratValid1115⟩
  · exact ⟨lratTexts1567, lratValid1567⟩
  · exact ⟨lratTexts1581, lratValid1581⟩
  · exact ⟨lratTexts1135, lratValid1135⟩
  · exact ⟨lratTexts1147, lratValid1147⟩
  · exact ⟨lratTexts1215, lratValid1215⟩
  · exact ⟨lratTexts1257, lratValid1257⟩
  · exact ⟨lratTexts1259, lratValid1259⟩
  · exact ⟨lratTexts1363, lratValid1363⟩
  · exact ⟨lratTexts1822, lratValid1822⟩
  · exact ⟨lratTexts1371, lratValid1371⟩
  · exact ⟨lratTexts1391, lratValid1391⟩
  · exact ⟨lratTexts1844, lratValid1844⟩
  · exact ⟨lratTexts1725, lratValid1725⟩
  · exact ⟨lratTexts1276, lratValid1276⟩
  · exact ⟨lratTexts1399, lratValid1399⟩
  · exact ⟨lratTexts1407, lratValid1407⟩
  · exact ⟨lratTexts1428, lratValid1428⟩
  · exact ⟨lratTexts1436, lratValid1436⟩
  · exact ⟨lratTexts1641, lratValid1641⟩
  · exact ⟨lratTexts1645, lratValid1645⟩
  · exact ⟨lratTexts1647, lratValid1647⟩
  · exact ⟨lratTexts1940, lratValid1940⟩
  · exact ⟨lratTexts1900, lratValid1900⟩
  · exact ⟨lratTexts1766, lratValid1766⟩
  · exact ⟨lratTexts1495, lratValid1495⟩
  · exact ⟨lratTexts1941, lratValid1941⟩
  · exact ⟨lratTexts1902, lratValid1902⟩
  · exact ⟨lratTexts1775, lratValid1775⟩
end Graham
