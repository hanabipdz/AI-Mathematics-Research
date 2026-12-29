from itertools import combinations
from src.finite import D,bits,rectangles
import json
from pathlib import Path
MASKS=json.loads((Path(__file__).parent/'masks.json').read_text())
def smask(g):return MASKS.get(str(g),(1<<27)-1)
def model(g):
 mask=smask(g)
 ids={}
 def edge(x,y):
  x,y=sorted((x,y));p,q=x>>3,y>>3;a,b=x&~y,y&~x;m=p^q
  d=tuple(((y>>i)&1)-((x>>i)&1) for i in range(3))
  if m==0:
   if next((v for v in d if v),1)<0:d=tuple(-v for v in d)
   key=('G',d)
  elif m==1:key=('A',d,(p>>1)&1)
  elif m==2:key=('S',d,0 if (mask>>bits[d])&1 else p&1)
  else:key=('O',p,q,a&7,b&7)
  return ids.setdefault(key,len(ids)+1)
 cs=set()
 for r in rectangles(5):
  c=tuple(sorted({edge(x,y) for x,y in combinations(r,2)}));cs.add(c);cs.add(tuple(-v for v in c))
 dirs=[tuple(int(i==j) for i in range(3)) for j in range(3)]
 for s in (3,5,6,7):
  for m in range(8):
   if not m&~s and not m&(s&-s):dirs.append(tuple((-1 if m>>j&1 else 1) if s>>j&1 else 0 for j in range(3)))
 code=1|((g-1024)<<3)
 for j,d in enumerate(dirs):cs.add((ids['G',d] if code>>j&1 else -ids['G',d],))
 ds=sorted(D,key=lambda d:bits[d])
 return len(ids),sorted(cs),[ids['A',d,0] for d in ds],[ids['A',d,1] for d in ds],[ids['S',d,0] for d in ds]
def write_cnf(p,n,cs):
 p.write_text(f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cs))
