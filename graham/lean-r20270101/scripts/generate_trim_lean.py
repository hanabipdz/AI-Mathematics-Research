import json
from pathlib import Path
p=Path(__file__).resolve().parents[1]
d=json.loads((p/'data/capacity-trim.json').read_text())
def ls(xs):return '['+','.join(map(str,xs))+']'
def tr(cs):return ';'.join(','.join(map(str,c)) if c else '0' for c in cs)
header="""import Graham.CapacityData
import Graham.SubCNF

namespace Graham
set_option maxRecDepth 1000000
-- Generated from the original certificates by dependency pruning.
"""
body='def capacityTrimIndices : List (List ℕ) := ['+','.join(ls(i) for i,_ in d)+']\n'
body+='def capacityTrimTraces : List String := ['+','.join('"'+tr(c)+'"' for _,c in d)+']\n'
body+="""
theorem capacity_trim_indices_valid : ∀ j : Fin 4, ∀ i ∈ capacityTrimIndices.getD j.val [],
    i < (augmented capacityBase capacityCover j.val).length := by
  native_decide

end Graham
"""
(p/'Graham/CapacityTrimData.lean').write_text(header+body)
for j in range(4):
 src=f"""import Graham.CapacityTrimData

namespace Graham
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem capacity_trim_replay_{j} :
    replay 200 (subCNF (augmented capacityBase capacityCover {j})
      (capacityTrimIndices.getD {j} [])) (parseTrace (capacityTrimTraces.getD {j} "")) = true := by
  native_decide

end Graham
"""
 (p/f'Graham/CapacityTrim{j}.lean').write_text(src)
