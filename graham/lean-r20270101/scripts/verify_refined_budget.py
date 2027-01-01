#!/usr/bin/env python3
"""Check the refined integer budget and its row keys using exact arithmetic."""
from pathlib import Path
import json
from math import comb

ROOT = Path(__file__).resolve().parents[1]
def require(condition, message):
    if not condition:
        raise ValueError(message)

def main():
    base = json.loads((ROOT / "data/budget8000.json").read_text())
    q = json.loads((ROOT / "data/budget7997.json").read_text())
    p, S, L, K = q["p"], 1 << 128, q["L"], q["K"]
    require((p, L, K) == (7997, 15, 1327104), "constants")
    require(q["tower_argument"] == 2*p+9, "tower")
    require(q["cheap"] == base["cheap"] and q["marked"] == base["marked"], "events")
    require([(r["t"],r["D"],r["m"]) for r in q["rows"]] ==
            [(r["t"],r["D"],r["m"]) for r in base["rows"]], "row keys")
    cost = 0
    for i, r in enumerate(q["rows"]):
        t,D,b,k,c,m = (r[x] for x in ("t","D","b","k","c","m"))
        require(2 <= t and D >= 1 and 1 <= b <= p and t <= 1 << b
                and t-1 <= k < 1 << b and c >= 0 and m >= 0, f"domain {i}")
        d = comb(k,t-1)
        B = comb(1 << b,t)*pow(D,t*(t-1)//2)
        require(S*(B+(1 << (p-b))*(k*d-comb(k,t))) <= c*(1 << p)*d,
                f"row {i}")
        cost += m*c
    require(K*L*S+(1 << p)*cost < (1 << p)*L*S, "strict budget")
    require(q["W"] == ((K*L*S+(1 << p)-1) >> p) + cost, "rounded cost")
    print(f"Verified {len(q['rows'])} rows; p={p}; tower argument={2*p+9}")
if __name__ == "__main__":
    main()
