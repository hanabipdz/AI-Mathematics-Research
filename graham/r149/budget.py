"""Recompute all raw types, profile intersections and the integer pigeonhole budget."""
from pathlib import Path
from collections import Counter
from itertools import product,permutations
from src.finite import bits
from model import smask
from math import comb
import json,struct,subprocess,tempfile,functools

from src.symmetry import trans,images
R=Path(__file__).resolve().parent
def count(db):
    raw={}
    # The projection is in physical axis order, before canonicalisation.
    # A normalized representative has its unique 1 on axis zero.
    for g in map(int,db):
        code=1|((g-1024)<<3)
        for mp in trans:
            y=sum(((code>>i)&1)<<j for i,j in enumerate(mp))
            if y&7!=1:continue
            # An unoriented direction permutation fixes a signed map up to central inversion.
            # Instead of using mp on directed differences here, we regenerate raw profiles.
            if y in raw:assert raw[y]==g
            raw[y]=g
    assert len(raw)==243
    assert set(raw)=={1|(k<<3) for g in map(int,db) for k in images(g-1024)}
    return raw
def budget(verbose=True):
    assert __debug__
    db=json.loads((R/'clusters.json').read_text())
    def cap(g,bit):
        z=db[str(g)].get(str(bit))
        if z is None:return None
        return z.get('M',len(z['clusters']))
    with tempfile.TemporaryDirectory() as td:
        d=Path(td);exe=d/'profiles'
        subprocess.run(['g++','-O3','-std=c++20',str(R/'src/profiles.cpp'),'-o',str(exe)],check=True)
        out=subprocess.run([str(exe)],input=''.join(f'{k}\n' for k in range(1024)),text=True,capture_output=True,cwd=d,check=True)
        sizes={1|(int(k)<<3):int(v) for k,v in (line.split() for line in out.stdout.splitlines()) if int(v)}
        raw=count(db)
        assert set(sizes)==set(raw)
        # Raw 27-bit file order is ternary little endian, d_i=-1,0,1.
        # For the second normalization swap horizontal tail coordinates 0,1, then flip colours.
        idxA=[(u+1)+3*(v+1)+9 for u,v in product((-1,0,1),repeat=2)]
        idxB=[(v+1)+3*(u+1)+9 for u,v in product((-1,0,1),repeat=2)]
        left={};right={};projected={}
        signed=list(product(permutations(range(3)),product((-1,1),repeat=3)))
        assert len(signed)==len(trans)
        # Map a representative direction to the actual oriented raw direction.
        def physical_mask(code,g):
            rep=1|((g-1024)<<3)
            for mp,(p,r) in zip(trans,signed):
                if sum(((rep>>i)&1)<<j for i,j in enumerate(mp))!=code:continue
                m=0
                for d,i in bits.items():
                    if smask(g)>>i&1:
                        j=sum((1+d[k]*r[k])*3**p[k] for k in range(3))
                        m|=1<<j
                assert m.bit_count()==smask(g).bit_count()
                assert all(m>>i&1 for i in idxA)
                return m
            raise AssertionError(code)
        for code,g in raw.items():
            k=code>>3
            f=(d/f'profiles_{k}.bin').read_bytes()
            assert len(f)==4*sizes[code]
            assert sizes[1|((g-1024)<<3)]==sizes[code]
            A=Counter();B=Counter()
            m=physical_mask(code,g)
            xs={x&m for x, in struct.iter_unpack('<I',f)}
            projected[code]=len(xs)
            for x in xs:
                A[sum(((x>>j)&1)<<i for i,j in enumerate(idxA))]+=1
                B[511^sum(((x>>j)&1)<<i for i,j in enumerate(idxB))]+=1
            left[code]=A;right[code]=B
    # 2 choices of initial colour, 6 second-block pairs and 6 ordered
    # incident pairs in the third block. Canonical ordering is fixed for each pair.
    cycle=[{0,1},{0,2},{0,3},{1,3},{2,3},{1,2}]
    assert len({tuple(sorted(e)) for e in cycle})==6
    assert all(len(cycle[i]&cycle[i-1])==1 for i in range(6))
    mult=2*6*6
    types=[]
    for a,g in raw.items():
        for b,h in raw.items():
            # The two tail directions (1,1,0) and (1,-1,0) are fixed up to
            # global sign under the swap. Their colours must be complementary.
            if ((a^b)>>3)&3 != 3:continue
            joint=sum(n*right[b][w] for w,n in left[a].items())
            if not joint:continue
            choices=[(cap(g,1)+cap(h,1)+1,joint,'AB')]
            if cap(g,0)!=None:choices.append((cap(g,1)+cap(g,0)+1,projected[a],'A'))
            if cap(h,0)!=None:choices.append((cap(h,1)+cap(h,0)+1,projected[b],'B'))
            types.append((a,b,g,h,tuple(choices)))
    assert all(projected[code]==projected[1|((g-1024)<<3)] for code,g in raw.items())
    # The policy is a certificate of a partition, not an optimality claim.
    # Each listed raw pair is assigned exactly one admissible mode.
    policy=json.loads((R/'policy.json').read_text())
    p=policy['p']
    modes={(a,z):mode for a,z,mode in policy['modes']}
    assert len(modes)==len(policy['modes'])==len(types)
    groups={}
    for a,z,g,h,options in types:
        mode=modes[a,z]
        opts={name:(t,D) for t,D,name in options}
        assert mode in opts
        key=mode,(a if 'A' in mode else 0),(z if 'B' in mode else 0)
        assert groups.setdefault(key,opts[mode])==opts[mode]
    freq=Counter(groups.values())
    scale=1<<60
    splits=policy['splits']
    assert set(splits)=={f'{t},{D}' for t,D in freq}
    def upper(t,D,b):
        target=pow(D,comb(t,2))<<(60*t)
        den=1<<(p-b)
        rhs=(target+den-1)//den
        lo=0;hi=1<<((rhs.bit_length()+t-1)//t)
        while hi-lo>1:
            mid=(lo+hi)//2
            if pow(mid,t)>=rhs:hi=mid
            else:lo=mid
        assert pow(hi,t)*den>=target and pow(hi-1,t)*den<target
        return hi
    rows=[]
    for (t,D),n in sorted(freq.items()):
        b=splits[f'{t},{D}']
        assert type(b)==int and 1<=b<=60 and b<p
        r=upper(t,D,b)
        rows.append((t,D,mult*n,b,r))
    W=sum(n*((t-1)*(1<<(60-b))+r) for t,D,n,b,r in rows)
    assert mult*(1<<18)*(1<<60)<1<<p
    assert W+1<scale
    result=dict(p=p,arg=2*p+8,groups=mult*len(groups),rows=len(rows),W=W,scale=scale,gap=scale-W-1)
    if verbose:
        table='t,D,multiplicity,b,r\n'+''.join(f'{t},{D},{n},{b},{r}\n' for t,D,n,b,r in rows)
        if (R/'weights.csv').exists():assert table==(R/'weights.csv').read_text()
        else:(R/'weights.csv').write_text(table)
        print(json.dumps(result,indent=2))
    return result
if __name__=='__main__':budget()
