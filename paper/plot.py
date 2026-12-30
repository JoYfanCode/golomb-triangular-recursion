"""Recreate the counterexample scatter plot without external libraries."""
from pathlib import Path
import math,sys
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'numeric'))
from signals import evalit
out,a=evalit(1300-178)
assert out[0]=='ok'
points=[]
for n in range(259,1301):
    y=a[n]/math.sqrt(n)
    assert 0<y<5.4
    color='evenblue' if n%2==0 else 'oddrust'
    points.append(r'\fill['+color+'] '+f'({(n-259)/100:.2f},{y:.5f}) circle (0.50pt);')
(root/'points.tex').write_text('\n'.join(points)+'\n',encoding='utf-8',newline='\n')
