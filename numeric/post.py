"""Cross-check the closed row formula against the original rational recursion.

Run python numeric/post.py for a short check or add --full for the full grid.
Only integers are used, including the two equality cases at the switch.
"""
from math import gcd
import sys

def check(m, a, b):
    # d = a/b, not necessarily in lowest terms.
    assert 2 <= m and 0 < (2*m-1)*a < b
    q = (b+a-1)//a
    R = (m+1)//2
    P, D = (b+a)*(m+R)-a*q*m, 2*a*m
    J = (P-1)//D
    K = (2*b-a*q+2*a-1)//(2*a)
    start = m+q*(q+1)//2
    stop = start + K*(q+K+1) - 1
    assert a*(q+2*K-2) < 2*b <= a*(q+2*K)
    seq = [0]+[1]*m
    for t in range(m+1, start):
        reads = [t-seq[t-i] for i in range(1, m+1)]
        assert 0 < min(reads) <= max(reads) < t
        seq.append(1+(a+b)*sum(seq[idx] for idx in reads)//(m*b))
    assert seq[start-q:start] == [q]*q and seq[start-q-1] == q-1
    drops = flags = smooth = 0
    for k in range(K):
        old = min(max(k-1,0),J)
        w, L = q+2*(k+1), min(k,J)
        unit = int(not (D*k < P <= D*k+D//2))
        flags += 1-unit
        for r in range(w):
            t = len(seq)
            reads = [t-seq[t-i] for i in range(1, m+1)]
            assert 0 < min(reads) <= max(reads) < t
            entries = [seq[index] for index in reads]
            val, rem = divmod((a+b)*sum(entries),m*b)
            val += 1
            dent = 0 if r%2==0 else 2 if r<2*L else unit if r==2*L+1 else 0
            assert val == w-dent, (m,a,b,t,k,r,val,w-dent)
            if r not in (2*old+1,2*old+2,2*old+3):
                assert min(entries) == max(entries) == val-2
                assert rem == m*(a*(val-2)-b)
                smooth += 1
            drops += int(val < seq[-1])
            seq.append(val)
        i = k+1
        z = max(0,i-J)
        assert drops + z*(z-1)//2 + flags == i*(i+1)//2
        # Theorem on the scaled, cumulative count of descents.
        h = max(0, 2*m*a*i-b*R)
        assert abs(8*m*m*a*a*drops-(2*m*a*i)**2+h*h) <= 16*m*m*a*b
    assert len(seq) == stop+1 and flags <= 1
    assert abs(8*m*m*a*a*drops - b*b*(2*m*R-R*R)) <= 32*m*m*a*b
    return K,stop-start+1,drops,flags,smooth,int(P%D==0),int(P%D==D//2)

def run(full):
    cases = [(m,a,b) for m in range(2,13) for a in range(1,13)
             for b in range((2*m-1)*a+1,95*a+1,a+1)]
    if not full:
        cases = cases[::80]
    totals = [0]*7
    distinct = set()
    for m,a,b in cases:
        g = gcd(a,b)
        distinct.add((m,a//g,b//g))
        totals = [x+y for x,y in zip(totals,check(m,a,b))]
    print("trials",len(cases),"distinct (m,d)",len(distinct))
    print("rows, entries, decreases, missing units, regular positions, integer cuts, half cuts")
    print(*totals)
    print("All checks passed.")
    print("m=3. Counts among post-departure positions only")
    for b in (12,24,48,96,192,384,768):
        k,n,d,_,_,_,_ = check(3,1,b)
        print(f"d=1/{b:<3} rows={k:>3} entries={n:>7} drops={d:>6} ratio={d/n:.8f}")

if __name__=="__main__":
    if not __debug__:raise SystemExit("Enable assertions.")
    run("--full" in sys.argv)
