from functools import lru_cache
from itertools import product

ROWS=[('I',6,(0,1,2,3,4),()),('II-1',7,(0,1,1),()),('II-2',7,(0,1),(5,)),('II-3',7,(0,),(4,5,6)),('II-4',8,(0,),(4,5,6)),('III-1',7,(0,1,1),()),('III-2',8,(0,1),(5,)),('III-3',13,(0,),(4,5,6)),('III-4a',9,(0,),(4,5,6,7)),('III-4b',14,(0,),(4,5,6)),('III-4c',11,(0,),(4,5,6)),('III-4d',9,(0,),(4,5,6)),('IV',10,(0,),(4,5))]
EXPECTED=[188,844424930131964,50331644,196604,3145724,844424930131964,844424930131964,3298534883324,70368744177660,52776558133244,12884901884,50331644,131068]

def solve(t, mins, chains, return_states=False):
    # Infinity encoded by None; finite bound exclusive (b < cap).
    # Every child has strictly smaller lexicographic caps or fewer chains.
    import heapq
    def key(s):
        caps,ch=s
        return tuple((0,0) if c is None else (1,-c) for c in caps)+((0,-len(ch)),)
    init=((None,)*len(mins),chains)
    best={init:t}; queue=[(key(init),0,init)]; serial=0; count=0; max_t=t
    while queue:
        _,_,s=heapq.heappop(queue); t=best[s]; caps,ch=s; count+=1; max_t=max(max_t,t)
        def push(caps2,ch2,t2):
            nonlocal serial
            dest=(caps2,ch2)
            if dest not in best:
                serial+=1; heapq.heappush(queue,(key(dest),serial,dest)); best[dest]=t2
            else: best[dest]=max(best[dest],t2)
        for i,d in enumerate(ch):
            if d<=t: push(caps,ch[:i]+ch[i+1:],2*t-d+1)
        for h,m in enumerate(mins):
            if t<1+h+2*m: continue
            cap=caps[h]; upper=(t-1-h)//2
            if cap is not None: upper=min(upper,cap-1)
            for b in range(m,upper+1):
                A=t-1-h-b; n=t+1; new=list(caps)
                for q in range(h,len(mins)):
                    lo=max(mins[q],b); hi=A-1 if caps[q] is None else min(caps[q]-1,A-1)
                    if hi>=lo: n+=(hi-lo+1)*(2*A-lo-hi)//2
                    new[q]=max(mins[q],b if caps[q] is None else min(caps[q],b))
                push(tuple(new),ch,n)
    return (max_t,count,best) if return_states else (max_t,count)

if __name__=='__main__':
    for row,expected in zip(ROWS,EXPECTED):
        name,t,mins,ch=row; value,count=solve(t,mins,ch); print(name,value,count,'OK' if value==expected else 'MISMATCH',flush=True)
        assert value==expected
