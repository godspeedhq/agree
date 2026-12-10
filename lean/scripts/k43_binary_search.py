# Stage 42: exhaustive search over binary (yes/no) group wills on the four 3-subsets of 4 parties.
# Counts locally consistent families (equal projections on shared pairs) and those with no joint outcome.
# Run: python -I lean/scripts/k43_binary_search.py
import itertools
from collections import defaultdict
edges=[tuple(x for x in range(4) if x!=v) for v in range(4)]
pts=list(itertools.product([0,1],repeat=4))
pairs=list(itertools.combinations(range(4),2))
def pm(mask,S):
    r=0
    for k,t in enumerate(pts):
        if mask>>k&1: r|=1<<(2*t[S[0]]+t[S[1]])
    return r
W={}  # edge -> list of (mask, {pair:proj})
for ei,e in enumerate(edges):
    L=[]
    loc=list(itertools.product([0,1],repeat=3))
    for bits in range(1,256):
        allowed={loc[j] for j in range(8) if bits>>j&1}
        mask=sum(1<<k for k,t in enumerate(pts) if tuple(t[i] for i in e) in allowed)
        L.append((mask,{S:pm(mask,S) for S in pairs if set(S)<=set(e)}))
    W[ei]=L
def common(a,b): return tuple(sorted(set(edges[a])&set(edges[b])))
idx={}
for ei in (1,2,3):
    keys=[common(a,ei) for a in range(ei)]
    d=defaultdict(list)
    for m,p in W[ei]: d[tuple(p[S] for S in keys)].append((m,p))
    idx[ei]=(keys,d)
n=0; found=[]
for m0,p0 in W[0]:
    ps=[p0]
    k1,d1=idx[1]
    for m1,p1 in d1.get(tuple(p0[S] for S in k1),[]):
        k2,d2=idx[2]
        for m2,p2 in d2.get((p0[k2[0]],p1[k2[1]]),[]):
            k3,d3=idx[3]
            for m3,p3 in d3.get((p0[k3[0]],p1[k3[1]],p2[k3[2]]),[]):
                n+=1
                if m0&m1&m2&m3==0: found.append((m0,m1,m2,m3))
print("LK families:",n,"with empty join:",len(found))
def loc(m,e): return sorted({tuple(pts[k][i] for i in e) for k in range(16) if m>>k&1})
found.sort(key=lambda f: sum(bin(x).count('1') for x in f))
for f in found[:3]:
    print([ (edges[i], loc(f[i],edges[i])) for i in range(4)])
