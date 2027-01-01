#!/usr/bin/env python3
"""Search the same occupancy model over a bounded set of integer parameters."""
from pathlib import Path
import json, sys
from math import comb
from functools import lru_cache

S = 1 << 128
choose = lru_cache(maxsize=500000)(comb)

def best(p, t, D, cap=10000):
    den = 1 << p
    r = t-1
    power = pow(D, t*r//2)
    answer = (S, 0, 0)
    for b in range(1, min(p, p//t+30)+1):
        M = 1 << b
        if M < t:
            continue
        B = choose(M,t)*power
        lo, hi = r, min(M-1,cap)
        while lo < hi:
            mid = (lo+hi)//2
            if den*(mid+1)*choose(mid,r) >= t*M*B:
                hi = mid
            else:
                lo = mid+1
        k = lo
        d = choose(k,r)
        num = t*M*B+r*(k+1)*den*d
        divisor = t*M*den*d
        c = (S*num+divisor-1)//divisor
        if c < answer[0]:
            answer = c,b,k
    return answer

def main():
    q = json.loads((Path(__file__).resolve().parents[1]/"data/budget8000.json").read_text())
    for p in map(int, sys.argv[1:] or ["7997","7996"]):
        W = (q["K"]*q["L"]*S+(1 << p)-1) >> p
        for row in q["rows"]:
            c,_,_ = best(p,row["t"],row["D"])
            W += row["m"]*c
        slack = q["L"]*S-W
        print(f"p={p} slack={slack} fraction={slack/(q['L']*S):.9f}", flush=True)
if __name__ == "__main__":
    main()
