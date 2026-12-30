"""Recreate the curve and sample table for the research note."""
from fractions import Fraction
from pathlib import Path
import math,csv
root=Path(__file__).resolve().parent
def node(k):
    return k-sum((Fraction(1,2*i) for i in range(1,k+1)),Fraction(0))
def inverse(t):
    k=0
    while node(k+1)<=t:k+=1
    return math.sqrt(k*k+2*(k+1)*(t-node(k)))
curve=[]
dots=[]
for k in range(8):
    values=[]
    for i in range(25):
        x=min(k+i/24,inverse(6))
        t=float(node(k))+(x*x-k*k)/(2*(k+1))
        values.append(f'({t:.6f},{x:.6f})')
        if x>=inverse(6):break
    curve.append('\\draw[bluep,very thick] '+'--'.join(values)+';')
    if k:dots.append('\\fill[bluep] '+values[0]+' circle (1.7pt);')
(root/'curve.tex').write_text('\n'.join(curve+dots)+'\n',encoding='utf-8')
out=[]
for d in csv.DictReader((root.parent/'evidence'/'cross.csv').read_text(encoding='utf-8').splitlines()):
    if d['m']=='3' and d['p']=='1':
        q,n,h=map(int,[d['q'],d['N'],d['value']])
        assert n==6*q*q
        out.append(f"{q} & {n:,} & {h:,} & {h/q:.6f} & {abs(h/q-inverse(6)):.6f} "+r'\\')
assert len(out)==5
(root/'table.tex').write_text('\n'.join(out)+'\n',encoding='utf-8')
print(node(7),49+16*(6-node(7)),inverse(6))
