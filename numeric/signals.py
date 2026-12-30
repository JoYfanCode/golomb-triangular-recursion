"""Evaluate the fixed 178-input internal rule on the canonical sequence.
Reproduce the two tables in Boundary/SignalSeed.lean and test both squared
inequalities. All comparisons are performed on integers.
"""
from math import isqrt
P=16
code=[None,None,None,None,1,1,0,1,4,0,8,4,1,8,12,12]
R=81
m=2*R+P
C=400
A=26
B=16
J=list(range(R+1,R+P+1))
def masks(p):
 H=[];L=[]
 for j in J:
    s=(p-j)%P
    if code[s] is None:continue
    (H if (p-code[s])%2==0 else L).append(j)
 return H,L
words=[masks(p) for p in range(P)]
for i,(h,l) in enumerate(words):
 for k,(g,q) in enumerate(words):
    if i!=k:assert set(h)&set(q) and set(l)&set(g),(i,k)
def decision(x):
 p=[i for i,(h,l) in enumerate(words) if min(x[j-1] for j in h)>max(x[j-1] for j in l)]
 assert len(p)<=1
 if p:return p[0]
 return -1
def get(r):return isqrt(4*(r+C)-1)+1+A,isqrt(r+C)-B
def assign(p,b,t):
    # nearest feasible value with chosen residue
    d=code[p]
    if p%2==0:return t if d is None else max(b,t-(t-d)%P)
    return b if d is None else min(t,b+(d-b)%P)
def evalit(N,debug=False):
 a=[1]*(m+1)
 store={}
 for r in range(1,N+1):
    n=m+r
    x=[a[n-a[n-j]] for j in range(1,m+1)]
    z=[x[j-1] for j in [1,m,*J]]
    b,t=min(z)+1,max(z)+1
    sig=decision(x)
    suff=1+max([i+1 for i in range(len(x)) if x[i]!=x[-1]] or [0])
    if sig<0:
        if suff!=r:return ('fallback',r,suff, x[-6:]),a
        y=t if r<R else assign(suff%P,b,t)
    else:y=assign(sig,b,t)
    if r<=m:
        if debug and (sig>=0 or r in [1,2,R-1,R,R+1,m]):print('seed',r,b,t,sig,suff,y)
        if sig>=0 and sig!=r%P:return ('collision',r,sig),a
        if tuple(x) in store:return ('duplicate',r,store[tuple(x)]),a
        store[tuple(x)]=r
    if r>m and sig!=r%P:return ('miss',r,sig),a
    if r>=R:
        h,l=get(r)
        p=r%P;d=code[p]
        if d is not None and y%P!=d:return ('parity',r,h,l,p,sig,d,b,t,y),a
        loss=0 if d is None else P-1
        if not (y>=h-loss if p%2==0 else y<=l+loss):return ('barrier',r,h,l,p,sig,d,b,t,y),a
    a.append(y)
 return ('ok',N,m,a[-20:]),a
def certificate():
    result,a=evalit(m)
    assert result[0]=='ok'
    word=sum(x<<(8*r) for r,x in enumerate(a[m:]))
    w=0
    for r in range(R,m+1):
        n=m+r
        x=[a[n-a[n-j]] for j in range(1,m+1)]
        for p,(h,l) in enumerate(words):
            if p==r%16:continue
            u=min(h,key=lambda j:x[j-1])
            v=max(l,key=lambda j:x[j-1])
            assert x[u-1]<=x[v-1], (r,p)
            w |= ((u-82)+(v-82)*16) << (8*((r-R)*16+p))
    return word,w
if __name__=='__main__':
    from pathlib import Path
    seed,masks_data=certificate()
    f=Path(__file__).resolve().parent.parent/'Boundary'/'SignalSeed.lean'
    if f.is_file():
        source=f.read_text(encoding="utf-8")
        assert 'def heights : Nat := '+hex(seed) in source
        assert 'def mismatches : Nat := '+hex(masks_data) in source
    print('Seed',hex(seed))
    print('Comparison witnesses',hex(masks_data))
    result,terms=evalit(10000)
    assert result[0]=='ok', result
    assert all(terms[n]**2<=n+222 if n%2 else terms[n]**2>=4*n for n in range(259,len(terms)))
    print('Integer test passed through n =',len(terms)-1)
