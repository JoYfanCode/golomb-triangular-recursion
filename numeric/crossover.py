"""Finite spot checks for the proposed scaling law. No floating-point floors."""
from fractions import Fraction
from math import lcm
import csv,sys
def run(m,p,q,T=6):
 assert p>0 and q>=1
 N=T*q*q//(p*p)
 c=[1]*(m+1)
 for n in range(m+1,N+1):
    y=sum(c[n-c[n-j]] for j in range(1,m+1))
    v=1+(q+p)*y//(m*q)
    if v>n:raise ArithmeticError((m,p,q,n,v))
    c.append(v)
 k=max(c)*p//q+1
 d=lcm(*range(1,k+1))
 base=[0]
 for i in range(1,k+1):
    base.append(base[-1]+(2*i-1)*(d//i)*q*q)
 def err(n,a):
    x=p*a
    j=x//q
    return base[j]+(x*x-(q*j)**2)*(d//(j+1))-2*d*p*p*n
 emax=0;loc=None; dev=None
 for i in range(1,N+1):
    v=err(i,c[i])
    if abs(v)>emax:
        loc=i;dev=v;emax=abs(v)
 assert loc is not None
 ratio=Fraction(emax,2*d*p*q)
 return [m,p,q,N,c[N],f'{p*c[N]/q:.6f}',loc,ratio.numerator,ratio.denominator,f'{float(ratio):.6f}']
if __name__=="__main__":
 w=csv.writer(sys.stdout,lineterminator='\n')
 w.writerow(['m','p','q','N','value','scaled_value','max_error_index','ratio_num','ratio_den','ratio_decimal'])
 for m in (1,3,7):
    for p,q in ((1,32),(1,64),(1,128),(1,256),(1,512),(3,385),(5,641),(7,895)):
        w.writerow(run(m,p,q))
        sys.stdout.flush()
