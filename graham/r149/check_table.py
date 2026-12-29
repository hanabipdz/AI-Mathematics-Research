"""Verify the final counting bound with integer arithmetic."""
from pathlib import Path
import csv
p=17472;scale=1<<60
seen=set();W=groups=0
with (Path(__file__).parent/'weights.csv').open() as f:
 rows=csv.reader(f);assert next(rows)==['t','D','multiplicity','b','r']
 for row in rows:
  t,D,n,b,r=map(int,row)
  assert (t,D) not in seen and 1<=b<=60 and min(t,D,n,r)>0
  seen.add((t,D));target=scale**t*D**(t*(t-1)//2)
  assert (r-1)**t*(1<<(p-b))<target<=r**t*(1<<(p-b))
  W+=n*((t-1)*(1<<(60-b))+r);groups+=n
assert (len(seen),groups,W)==(250,209376,1147933650892360464)
assert 72*(1<<18)*(1<<60)<1<<p
assert scale-W-1==4987853714486511>0
assert 2*p+8==34952
print('rows',len(seen),'groups',groups,'W',W,'gap',scale-W-1,'argument',2*p+8)
