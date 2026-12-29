"""Verify pure-colour class covers, orbit coverage and RUP certificates."""
from pathlib import Path
import gzip,subprocess,tempfile,sys,json,struct,shutil,os
from concurrent.futures import ThreadPoolExecutor
from model import model,write_cnf,bits
from src.symmetry import images
R=Path(__file__).resolve().parent
def instance(g,h,bit,cl):
 n,cs,a,b,s=model(g)
 for ar in (a,b):
  cs.append((ar[26] if bit else -ar[26],))
  ls=list(range(n+1,n+1+len(cl)));n+=len(ls);cs.append(tuple(ls))
  for l,x in zip(ls,cl):
   cs.extend((-l,t if x>>j&1 else -t) for j,t in enumerate(ar) if h>>j&1)
 assert n<=1092 and all(0<abs(x)<=n for c in cs for x in c)
 return n,cs
def main():
 assert __debug__ and sys.byteorder=='little'
 db=json.loads((R/'clusters.json').read_text());jobs=[];coverage=set()
 with tempfile.TemporaryDirectory() as tmp:
  d=Path(tmp)
  for name in ['profiles','verify_direct']:
   subprocess.run(['g++','-std=c++20','-O3',str(R/'src'/f'{name}.cpp'),'-o',str(d/name)],check=True)
  out=subprocess.run([str(d/'profiles')],cwd=d,input=''.join(f'{i}\n' for i in range(1024)),capture_output=True,text=True,check=True)
  sizes={1024+int(k):int(v) for k,v in (l.split() for l in out.stdout.splitlines()) if int(v)>0}
  perm=[bits[tuple((i//(3**j))%3-1 for j in range(3))] for i in range(27)]
  assert sorted(perm)==list(range(27))
  for gs,both in db.items():
   g=int(gs);assert g in sizes and '1' in both
   orbit=set(1024+k for k in images(g-1024))
   assert all(sizes[k]==sizes[g] for k in orbit)
   assert not coverage & orbit
   coverage.update(orbit)
   raw=(d/f'profiles_{g-1024}.bin').read_bytes()
   xs={sum(((x>>i)&1)<<j for i,j in enumerate(perm)) for (x,) in struct.iter_unpack('<I',raw)}
   assert len(xs)==sizes[g]
   for color,entry in both.items():
    assert int(color)==entry['bit'] and entry['g']==g
    bit=entry['bit'];h=entry['h'];cls=entry['clusters']
    assert bit in [0,1] and 0<=h<1<<26
    want={x&h for x in xs if x>>26==bit}
    assert want==set(x for c in cls for x in c)
    assert all(c and len(c)==len(set(c)) for c in cls)
    den=entry.get('scale',1);weights=entry.get('weights',[1]*len(cls))
    assert type(den)==int and den>0 and len(weights)==len(cls)
    assert all(type(w)==int and w>=0 for w in weights)
    assert all(sum(w for w,c in zip(weights,cls) if x in c)>=den for x in want)
    assert entry.get('M',len(cls))==sum(weights)//den
    for i,c in enumerate(cls):jobs.append((f'{g}_{bit}_{i}',g,h,bit,c))
    print('base',g,'bit',bit,'D',len(xs),'labels',len(want),'bound',sum(weights)//den,flush=True)
  assert coverage==set(sizes)
  print('All 1024 mixed-unit bases checked,',len(coverage),'feasible,',len(db),'representatives',flush=True)
  def check(job):
   key,g,h,bit,c=job
   with tempfile.TemporaryDirectory(dir=d) as sub:
    sub=Path(sub);cn=sub/'in';pf=sub/'proof';store=R/'proofs'/(key+'.rup')
    write_cnf(cn,*instance(g,h,bit,c))
    with store.open('rb') as a,pf.open('wb') as b:shutil.copyfileobj(a,b)
    q=subprocess.run([str(d/'verify_direct'),str(cn),str(pf)],capture_output=True,text=True)
    assert q.returncode==0 and q.stdout.startswith('VERIFIED '),(key,q.stdout,q.stderr)
    return int(q.stdout.split()[1])
  with ThreadPoolExecutor(max_workers=int(os.environ.get('WORKERS',3))) as ex:
   steps=0
   for i,step in enumerate(ex.map(check,jobs)):
    steps+=step
    if not (i+1)%100:print(i+1,'proofs checked',flush=True)
  assert {p.name for p in (R/'proofs').glob('*.rup')}=={j[0]+'.rup' for j in jobs}
  print('Verified',len(jobs),'RUP certificates',steps,'RUP steps',flush=True)
  return {g:sizes[int(g)] for g in db}
if __name__=='__main__':main()
