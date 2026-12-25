from check_pair_bounds import *
import sys
for spec in sys.argv[1:]:
    d,k = map(int,spec.split(','))
    delta=2*d*(d-1); cut=delta-k
    a=3*k//2-Fraction(1,3)-delta
    b=Fraction(d*d,2)+2*d-1
    target=2+Fraction(2*(k%2),delta)
    first=floor(a*target)+1
    last=ceil((b*(b+cut)-target*a*(a+cut))/(b-a))-1
    n=last;cap=ceil((a+cut)*(n-target*a))-1
    try:
        print('ok',d,k,n,cap,certify(d,cut,n,cap,(2*n+d-1)//d,2*n),flush=True)
    except ArithmeticError as e:print('failed',d,k,str(e),flush=True)
