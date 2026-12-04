import itertools, cmath, math
def rows_int(rs): return [int(r,2) if isinstance(r,str) else r for r in rs]
def span(G):
    S=[0]
    for g in G: S=S+[x^g for x in S]
    return S
def rank(vs):
    basis=[]
    for v in vs:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v)
    return len(basis)
def N(G,n):
    k=rank(G); cnt=0
    for S in itertools.combinations(range(n),k):
        cols=[]
        for j in S:
            c=0
            for i,g in enumerate(G):
                if g>>(n-1-j)&1: c|=1<<i
            cols.append(c)
        if rank(cols)==k: cnt+=1
    return cnt
def dot(a,b): return bin(a&b).count('1')&1
def wt(a): return bin(a).count('1')
def invariants(G,n):
    C=span(G); k=rank(G)
    H=[c for c in C if all(dot(c,g)==0 for g in G)]
    h=round(math.log2(len(H)))
    R=[r for r in C if all(dot(r,c)==wt(c)&1 for c in G)]
    B=0
    for x in H: B|=x
    s=wt(B); t=wt(R[0]&~B)
    W=sum(1j**wt(c) for c in C)
    eps=int(all(wt(x)%4==0 for x in H))
    beta=gamma=None
    if eps:
        beta=round(cmath.phase(W)/(math.pi/4))%8; gamma=((k-h-beta)//2)%4 if (k-h-beta)%2==0 else None
    wd=[0]*(n+1)
    for c in C: wd[wt(c)]+=1
    return dict(k=k,h=h,s=s,t=t,eps=eps,beta=beta,gamma=gamma,wd=wd,R=sorted(wt(r) for r in R))
