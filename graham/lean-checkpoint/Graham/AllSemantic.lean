import Graham.Data.Bases
import Graham.SemanticData.Rep1130
import Graham.SemanticData.Rep1146
import Graham.SemanticData.Rep1240
import Graham.SemanticData.Rep1241
import Graham.SemanticData.Rep1273
import Graham.SemanticData.Rep1424
import Graham.SemanticData.Rep1430
import Graham.SemanticData.Rep1488
import Graham.SemanticData.Rep1489
import Graham.SemanticData.Rep1494
import Graham.SemanticData.Rep1055
import Graham.SemanticData.Rep1087
import Graham.SemanticData.Rep1114
import Graham.SemanticData.Rep1115
import Graham.SemanticData.Rep1567
import Graham.SemanticData.Rep1581
import Graham.SemanticData.Rep1135
import Graham.SemanticData.Rep1147
import Graham.SemanticData.Rep1215
import Graham.SemanticData.Rep1257
import Graham.SemanticData.Rep1259
import Graham.SemanticData.Rep1363
import Graham.SemanticData.Rep1822
import Graham.SemanticData.Rep1371
import Graham.SemanticData.Rep1391
import Graham.SemanticData.Rep1844
import Graham.SemanticData.Rep1725
import Graham.SemanticData.Rep1276
import Graham.SemanticData.Rep1399
import Graham.SemanticData.Rep1407
import Graham.SemanticData.Rep1428
import Graham.SemanticData.Rep1436
import Graham.SemanticData.Rep1641
import Graham.SemanticData.Rep1645
import Graham.SemanticData.Rep1647
import Graham.SemanticData.Rep1940
import Graham.SemanticData.Rep1900
import Graham.SemanticData.Rep1766
import Graham.SemanticData.Rep1495
import Graham.SemanticData.Rep1941
import Graham.SemanticData.Rep1902
import Graham.SemanticData.Rep1775

namespace Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all_corresponds_proved : ∀ b ∈ allBases, Corresponds b := by
  intro b hb
  simp only [allBases, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact corresponds_of_semantic semanticValid1130
  · exact corresponds_of_semantic semanticValid1146
  · exact corresponds_of_semantic semanticValid1240
  · exact corresponds_of_semantic semanticValid1241
  · exact corresponds_of_semantic semanticValid1273
  · exact corresponds_of_semantic semanticValid1424
  · exact corresponds_of_semantic semanticValid1430
  · exact corresponds_of_semantic semanticValid1488
  · exact corresponds_of_semantic semanticValid1489
  · exact corresponds_of_semantic semanticValid1494
  · exact corresponds_of_semantic semanticValid1055
  · exact corresponds_of_semantic semanticValid1087
  · exact corresponds_of_semantic semanticValid1114
  · exact corresponds_of_semantic semanticValid1115
  · exact corresponds_of_semantic semanticValid1567
  · exact corresponds_of_semantic semanticValid1581
  · exact corresponds_of_semantic semanticValid1135
  · exact corresponds_of_semantic semanticValid1147
  · exact corresponds_of_semantic semanticValid1215
  · exact corresponds_of_semantic semanticValid1257
  · exact corresponds_of_semantic semanticValid1259
  · exact corresponds_of_semantic semanticValid1363
  · exact corresponds_of_semantic semanticValid1822
  · exact corresponds_of_semantic semanticValid1371
  · exact corresponds_of_semantic semanticValid1391
  · exact corresponds_of_semantic semanticValid1844
  · exact corresponds_of_semantic semanticValid1725
  · exact corresponds_of_semantic semanticValid1276
  · exact corresponds_of_semantic semanticValid1399
  · exact corresponds_of_semantic semanticValid1407
  · exact corresponds_of_semantic semanticValid1428
  · exact corresponds_of_semantic semanticValid1436
  · exact corresponds_of_semantic semanticValid1641
  · exact corresponds_of_semantic semanticValid1645
  · exact corresponds_of_semantic semanticValid1647
  · exact corresponds_of_semantic semanticValid1940
  · exact corresponds_of_semantic semanticValid1900
  · exact corresponds_of_semantic semanticValid1766
  · exact corresponds_of_semantic semanticValid1495
  · exact corresponds_of_semantic semanticValid1941
  · exact corresponds_of_semantic semanticValid1902
  · exact corresponds_of_semantic semanticValid1775
end Graham
