exec(open('cycstar.py').read().split('for units')[0])
from sympy import divisors,primerange,primitive_root
for p in primerange(5,2500):
 q=(p-1)//2
 for d in divisors(q)[:-1]:
    if d<4:continue
    g=pow(primitive_root(p),q//d,p)
    X={min(pow(g,i,p),-pow(g,i,p)%p)for i in range(d)}
    if not good(X,p):
        print('bad',p,d,sorted(X)[:12],flush=True);quit()
print('none',flush=True)
