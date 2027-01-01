#!/usr/bin/env python3
"""Generate a RUP refutation of the concrete profile-cover obligation."""
import json, re
from pathlib import Path
root = Path(__file__).resolve().parents[1]
data = json.loads((root/'data/capacity.json').read_text())
src = (root/'Graham/CoverSearch.lean').read_text()
rects = [tuple(map(int, q)) for q in re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)', src.split('def rects4 :',1)[1].split('def rectSources',1)[0])]
T=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1),
 (1,1,0),(1,-1,0),(-1,-1,0),(-1,1,0),(1,0,1),(1,0,-1),
 (-1,0,-1),(-1,0,1),(0,1,1),(0,1,-1),(0,-1,-1),(0,-1,1),
 (1,1,1),(1,-1,1),(1,1,-1),(1,-1,-1),(-1,-1,-1),(-1,1,-1),
 (-1,-1,1),(-1,1,1),(0,0,0)]
B=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),
 (1,0,-1),(0,1,1),(0,1,-1),(1,1,1),(1,-1,1),(1,1,-1),(1,-1,-1)]
def diff(a,b): return tuple(y-x for x,y in zip(a,b))
def normal(d): return tuple(-x for x in d) if next((x for x in d if x),0)<0 else d
def bits(n): return tuple(n>>i&1 for i in range(4))
def source(a,b):
 a,b=bits(a),bits(b)
 if a[3]==b[3]:
  d=normal(diff(a[:3],b[:3]))
  return ('c', ((1+8*(data['g']-1024))>>B.index(d))&1 if d in B else 0)
 if a[3]: a,b=b,a
 return ('v',T.index(diff(a[:3],b[:3]))+1)
clauses=[]
for a,b,c,d in rects:
 ss=[source(x,y) for x,y in [(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)]]
 for want in (0,1):
  clauses.append(tuple((28 if k=='c' else v)*(1 if ((v!=want) if k=='c' else (not want)) else -1) for k,v in ss))
clauses.append((28,))
clauses.append((27 if data['cover']['bit'] else -27,))
m=data['cover']['mask']
for group in data['cover']['labels']:
 for v in group:
  clauses.append(tuple((i+1)*(-1 if (v>>i)&1 else 1) for i in range(27) if m>>i&1))
initial=list(clauses)
proof=[]
def propagate(cs, decisions):
 ass={}
 todo=list(decisions)
 while True:
  while todo:
   l=todo.pop()
   v=abs(l); b=l>0
   if v in ass:
    if ass[v]!=b:return None
   else:ass[v]=b
  for c in cs:
   if any(ass.get(abs(l)) == (l>0) for l in c if abs(l) in ass):continue
   rem=[l for l in c if abs(l) not in ass]
   if not rem:return None
   if len(rem)==1:todo.append(rem[0])
  if not todo:return ass
def solve(decisions):
 ass=propagate(clauses,decisions)
 if ass is None:
  c=tuple(-l for l in decisions); clauses.append(c); proof.append(c);return
 counts={}
 for c in clauses:
  if any(ass.get(abs(l)) == (l>0) for l in c if abs(l) in ass):continue
  for l in c:
   if abs(l) not in ass:counts[abs(l)]=counts.get(abs(l),0)+1
 if not counts:raise RuntimeError('SAT '+str(ass))
 v=max(counts,key=counts.get)
 solve(decisions+[v]);solve(decisions+[-v])
 c=tuple(-l for l in decisions);clauses.append(c);proof.append(c)
solve([])
# Keep only the clauses actually used by unit propagation for the final conflict.
def dependencies(index):
 all_clauses=initial+proof[:index]
 target=proof[index]
 ass={abs(l): l<0 for l in target}
 reason={v:None for v in ass}
 while True:
  changed=False
  for j,c in enumerate(all_clauses):
   if any(ass.get(abs(l)) == (l>0) for l in c if abs(l) in ass):
    continue
   rem=list(dict.fromkeys(l for l in c if abs(l) not in ass))
   if not rem:
    used=set()
    def visit_clause(k):
     if k in used:return
     used.add(k)
     for l in all_clauses[k]:
      v=abs(l)
      if v in ass and ass[v] != (l>0) and reason[v] is not None:
       visit_clause(reason[v])
    visit_clause(j)
    return {k-len(initial) for k in used if k>=len(initial)}
   if len(rem)==1:
    l=rem[0];ass[abs(l)]=l>0;reason[abs(l)]=j;changed=True
  if not changed:raise RuntimeError('non-RUP step '+str(index))
used=set()
def retain(i):
 if i in used:return
 used.add(i)
 for j in dependencies(i):retain(j)
retain(len(proof)-1)
proof=[c for i,c in enumerate(proof) if i in used]
trace=';'.join(','.join(map(str,c)) if c else '0' for c in proof)
(root/'data/capacity-cover.rup').write_text(trace+'\n')
print('rectangles',len(rects),'proof clauses',len(proof),'bytes',len(trace))
