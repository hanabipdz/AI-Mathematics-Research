#!/usr/bin/env python3
"""Check the capacity demand inventory against the Lean slot-index tables."""
from pathlib import Path
import json, re
ROOT = Path(__file__).resolve().parents[1]
def main():
    q=json.loads((ROOT/"data/budget7997.json").read_text())
    inv=json.loads((ROOT/"data/slot_capacity_inventory7997.json").read_text())["events"]
    codes=json.loads((ROOT/"data/cycle-input.json").read_text())["codes"]
    index={c:i for i,c in enumerate(codes)}
    text=(ROOT/"GrahamR/EventRowsData.lean").read_text()
    single_text=text.split("def singleBudgetIndices : Array ℕ := #[",1)[1].split("]",1)[0]
    single=list(map(int,single_text.split(",")))
    joint_text=text.split("def jointBudgetIndices : Array (Array ℕ) := #[",1)[1].split("\n]",1)[0]
    joint=[list(map(int,x.split(","))) for x in re.findall(r"#\[([\d,]+)\]",joint_text)]
    if len(single)!=len(codes) or len(joint)!=len(codes):
        raise ValueError("index dimensions")
    expected=[("joint" if b else "single",[a,b] if b else [a]) for a,b in q["cheap"]]
    expected += [("marked",[a]) for a in q["marked"]]
    if [(e["kind"],e["codes"]) for e in inv]!=expected:
        raise ValueError("event list")
    for e in inv:
        ids=[index[c] for c in e["codes"]]
        row=single[ids[0]] if len(ids)==1 else joint[ids[0]][ids[1]]
        if row!=e["row"] or not 0<=row<len(q["rows"]):
            raise ValueError(f"row mismatch {e}")
    print(f"Verified {len(inv)} capacity demands and their Lean row indices")
if __name__=="__main__":
    main()
