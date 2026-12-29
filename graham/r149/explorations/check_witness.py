"""Check the local counterexample to the proposed threshold 50."""
from pathlib import Path
from threshold import make,lookup
n,clauses,candidates=make(50)
v=[0]+[int(c) for c in (Path(__file__).parent/'threshold50.model').read_text().strip()]
assert len(v)==n+1
assert all(any(bool(v[abs(x)])==(x>0) for x in c) for c in clauses)
best=[]
for guard,a,b in candidates:
 if [v[x] for x in guard]!=[0,0,1]:continue
 pa=sum(v[x]<<i for i,x in enumerate(a))
 pb=sum((1-v[x])<<i for i,x in enumerate(b))
 ma,za=lookup.get(pa,(None,None));mb,zb=lookup.get(pb,(None,None))
 opts=[]
 if ma is None or mb is None:opts.append(0)
 if ma is not None and za is not None:opts.append(ma+za+1)
 if mb is not None and zb is not None:opts.append(mb+zb+1)
 if ma is not None and mb is not None:opts.append(ma+mb+1)
 best.append(min(opts))
assert best and min(best)>50
print('Local witness checked',len(best),'eligible choices, minimum',min(best))
