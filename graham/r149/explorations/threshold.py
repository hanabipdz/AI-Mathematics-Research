from itertools import combinations
from pathlib import Path
import sys,subprocess,time,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from src.finite import rectangles
from src.symmetry import D,images
db=json.load(open(ROOT/'clusters.json'))
lookup={}
for gs,z in db.items():
 g=int(gs);m1=z['1'].get('M',len(z['1']['clusters']));q=z.get('0')
 m0=None if q is None else q.get('M',len(q['clusters']))
 for k in images(g-1024):
  p=1|(k<<3)
  assert p not in lookup or lookup[p]==(m1,m0)
  lookup[p]=(m1,m0)
assert len(lookup)==243

def make(T,swap=True):
 ids={};cs=set();n=0
 def fresh():
  nonlocal n
  n+=1;return n
 def edge(x,y):
  def key(x,y):
   a,b=x&1,y&1;c,d=(x>>1)&3,(y>>1)&3;e,f=x>>3,y>>3
   return (None if a==b else (a,b),None if c==d else (c,d),None if e==f else (e,f))
  k=min((key(x,y),key(y,x)),key=repr)
  if k not in ids:ids[k]=fresh()
  return ids[k]
 def add(c):cs.add(tuple(sorted(set(c))))
 for r in rectangles(5):
  c=[edge(x,y) for x,y in combinations(r,2)]
  add(c);add([-v for v in c])
 add([edge(0,1)])
 def variables(ax):
  def vert(z):return sum(ax[i][(z>>i)&1] for i in range(3))
  return tuple(edge(vert(sum((v<0)<<i for i,v in enumerate(d))),vert(sum((v>0)<<i for i,v in enumerate(d)))) for d in D)
 # The label of each actual pattern implies every applicable predicate.
 vals=sorted({m for m,_ in lookup.values() if m<T})
 cache={}
 candidates=[]
 def flags(vs,flip):
  key=vs,flip
  if key in cache:return cache[key]
  single=fresh();le={m:fresh() for m in vals};cache[key]=(single,le)
  for k in range(1024):
   pat=1|(k<<3)
   m1,m0=lookup.get(pat,(None,None))
   clause=[-v if ((pat>>i&1)^flip) else v for i,v in enumerate(vs) if i>=3]
   if m1 is None or (m0 is not None and m1+m0+1<=T):add(clause+[single])
   if m1 is not None:
    for m in vals:
     if m1<=m:add(clause+[le[m]])
  return single,le
 pairs=list(combinations(range(4),2))
 for sh,th in (((1,3),(3,1)) if swap else ((1,3),)):
  for s in pairs:
   for a in pairs:
    for b in pairs:
     if a==b or len(set(a)&set(b))!=1:continue
     c=next(iter(set(a)&set(b)));aa=next(v for v in a if v!=c);bb=next(v for v in b if v!=c)
     u=edge(s[0]<<sh,s[1]<<sh);va=edge(c<<th,aa<<th);vb=edge(c<<th,bb<<th)
     av=variables([(0,1),(s[0]<<sh,s[1]<<sh),(c<<th,aa<<th)])
     sa,la=flags(av,0)
     bv=variables([(s[0]<<sh,s[1]<<sh),(0,1),(c<<th,bb<<th)])
     sb,lb=flags(bv,1)
     candidates.append(([u,va,vb],av,bv))
     guard=[u,va,-vb] # valid exactly when u=0, va=0, vb=1
     add(guard+[-sa]);add(guard+[-sb])
     for m in vals:
      v=max((q for q in vals if q<=T-1-m),default=None)
      if v is not None:add(guard+[-la[m],-lb[v]])
 return n,sorted(cs),candidates
