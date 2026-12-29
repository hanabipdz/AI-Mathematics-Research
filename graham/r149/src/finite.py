"""Deterministic finite CNF encodings used by the R33 certificates."""
from itertools import product,combinations
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parents[1]
D=list(product((-1,0,1),repeat=3))
bits={}
i=0
for s in (1,2,4,3,5,6,7):
 for m in range(16):
  support=s|8
  if m&~support or m&(support&-support):continue
  d=tuple(((-1 if m>>j&1 else 1)*(-1 if m&8 else 1)) if s>>j&1 else 0 for j in range(3))
  bits[d]=i;i+=1
bits[(0,0,0)]=26
assert len(bits)==27 and i==26
FULL=(1<<27)-1
def keepmask(m):return m


def rectangles(d):
 full=(1<<d)-1
 for a in range(1,full+1):
  for b in range(1,a):
   if a&b:continue
   free=full^((a&-a)|(b&-b));z=free
   while True:
    yield (z,z^a,z^b,z^a^b)
    if not z:break
    z=(z-1)&free

