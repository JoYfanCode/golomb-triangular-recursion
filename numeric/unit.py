"""Cross-check the single-unit formula in UnitCase. Python 3.10+.
All comparisons use integers. No result here is an input to Lean.
"""
from collections import Counter
from random import Random
def predict(m,H,r,e,t):
    if e==-1:
        if not r:return {0:-1}
        if r<m:return dict.fromkeys(range(r,r+min(m,1+t)),-1)
        return {r+t:-1}
    if not r:
        out={0:1,1:-1}
        b=0 if m==2 else max(0,min(m,2*t-1,t+(m-3)//2))
        out.update(dict.fromkeys(range(3,3+b),-1))
        return out
    if r<m-1:return {r:1} if not t else {}
    out={r+t:1}
    out.update(dict.fromkeys(range(min(t,max(0,m-(H-r)+1))),-1))
    return out

def exp(m,H,r,e,last):
    a=[1]*(m-1)+[n for n in range(1,H) for _ in range(n)]
    up=Counter()
    for t in range(last+1):
        k=H+t
        w=predict(m,H,r,e,t)
        for i in range(k):
            values=[a[-j] for j in a[-m:]]
            act=1+sum(values)//m
            if (t,i)==(0,r):
                assert act==k
                act+=e
            if act!=k+w.get(i,0) or max(values)-min(values)>1:
                return t,i,values,act,k+w.get(i,0)
            a.append(act)
        up.update(a[-k:])
    for v in range(H+m,H+last):
        if up[v]!=v:return 'count',v,up[v]
    if e==1 and r==H-1:
        if up[H+m-1]!=H+m:return 'opt',H+m,up[H+m-1]
    return None


def run():
    if not __debug__: raise RuntimeError("Enable assertions")
    cases=terms=0
    for m in range(2,17):
        for H in range(2*m+4,2*m+9):
            for r in range(H):
                for e in (-1,1):
                    last=m+4
                    check=exp(m,H,r,e,last)
                    assert check is None,(m,H,r,e,check)
                    cases+=1
                    terms+=(1+last)*H+(1+last)*last//2
    print("All positions, both signs with m=2..16:",cases,"experiments,",terms,"positions")
    rng=Random(469)
    for m in [17,23,37,48,64]:
        H=2*m+4+rng.randrange(20)
        for r in [0,1,m-2,m-1,m,m+1,H-m-1,H-m,H-2,H-1,rng.randrange(H)]:
            for e in (-1,1):
                last=m+4
                check=exp(m,H,r,e,last)
                assert check is None,(m,H,r,e,check)
                cases+=1
                terms+=(1+last)*H+(1+last)*last//2
    print("Including selected positions for m=17,23,37,48,64:",cases,"experiments,",terms,"positions")
    print("Predicted rows, adjacent inputs, eventual counts and the sharpness witness all agree.")
if __name__=="__main__":run()
