from itertools import permutations,product
def norm(d):
 return tuple(x*(next(v for v in d if v)) for x in d)
def dirs():
 a=[tuple(int(i==j) for i in range(3)) for j in range(3)]
 for s in (3,5,6,7):
  for m in range(8):
   if not m&~s and not m&(s&-s):a.append(tuple((-1 if m>>j&1 else 1) if s>>j&1 else 0 for j in range(3)))
 return a
D=dirs();index={norm(d):i for i,d in enumerate(D)}
trans=[]
for p in permutations(range(3)):
 for r in product((-1,1),repeat=3):
  mp=[]
  for d in D:
   v=[0]*3
   for j in range(3):v[p[j]]=d[j]*r[j]
   mp.append(index[norm(v)])
  trans.append(mp)
def images(k):
 code=1|(k<<3)
 for mp in trans:
  z=sum(((code>>i)&1)<<j for i,j in enumerate(mp))
  for a in (z,z^8191):
   if a&7==1:yield a>>3
