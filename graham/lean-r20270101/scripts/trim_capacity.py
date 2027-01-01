import ast,json,re
from pathlib import Path
p=Path(__file__).resolve().parents[1]
s=(p/'Graham/CapacityData.lean').read_text()
f=ast.literal_eval(s.split('def capacityFormula : CNF := ',1)[1].splitlines()[0].replace('true','True').replace('false','False'))
f=[tuple(n if b else -n for n,b in c) for c in f]
data=json.loads((p/'data/capacity.json').read_text());cv=data['cover'];m=cv['mask']
def augmented(j):
 labs=cv['labels'][j]; start=149
 def select(arr,start):
  return [tuple(range(start,start+len(labs)))] + [
   (-(start+k), (arr[i] if (v>>i)&1 else -arr[i]))
   for k,v in enumerate(labs) for i in range(27) if (m>>i)&1]
 return f+[(27 if cv['bit'] else -27,)]+select(list(range(1,28)),start)+[(54 if cv['bit'] else -54,)]+select(list(range(28,55)),start+len(labs))
def masks(c):
 p=n=0
 for l in c:
  if l>0:p|=1<<(l-1)
  else:n|=1<<(-l-1)
 return p,n
def trim(j,trace):
 base=augmented(j)
 proof=[tuple(map(int,c.split(','))) if c!='0' else () for c in trace.split(';')]
 allc=base+proof; ms=[masks(c) for c in allc]; nbase=len(base); memo={}
 def deps(k):
  if k in memo:return memo[k]
  tr=fa=0; reason={}
  for l in allc[k]:
   bit=1<<(abs(l)-1)
   if l>0:fa|=bit
   else:tr|=bit
  while True:
   changed=False
   for h in range(k):
    po,ne=ms[h]
    if po&tr or ne&fa:continue
    rem=(po|ne)&~(tr|fa)
    if not rem:
     used=set()
     def visit(a):
      if a in used:return
      used.add(a)
      po,ne=ms[a]
      # Only assignments falsifying a literal of the clause are reasons.
      bits=(po&fa)|(ne&tr)
      while bits:
       bit=bits&-bits;bits-=bit
       z=bit.bit_length()-1
       if z in reason:visit(reason[z])
     visit(h);memo[k]=used;return used
    if rem&(rem-1)==0:
     bit=rem;z=bit.bit_length()-1
     if po&bit:tr|=bit
     else:fa|=bit
     reason[z]=h;changed=True
   if not changed:raise ValueError(('not RUP',j,k,allc[k]))
 used=set()
 def visit(k):
  if k in used:return
  used.add(k)
  if k>=nbase:
   for v in deps(k):
    if v!=k:visit(v)
 visit(len(allc)-1)
 bi=sorted(k for k in used if k<nbase)
 pi=sorted(k for k in used if k>=nbase)
 print(j,'base',len(base),'->',len(bi),'proof',len(proof),'->',len(pi),flush=True)
 return bi,[allc[k] for k in pi]
out=[trim(j,trace) for j,trace in enumerate(data['traces'])]
(p/'data/capacity-trim.json').write_text(json.dumps(out,separators=(',',':')))
