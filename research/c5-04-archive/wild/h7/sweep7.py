from comp7 import *
from dup7 import best
import dup7
dup7.cov=cache(dup7.cov)
import ast
V=[np.array(ast.literal_eval(l[l.index('['):])) for l in Path('opt7.log').read_text().splitlines() if 'optimized'in l]
def test(m):
 n=37
 low=height(n,m)
 upper=min(best(n,v[:-2],m,*v[-2:])for v in V)
 A=probe(n,m,mode=2,verbose=False)
 p=make(n,7,m)[0]
 dset=[(0,low),(500,low//2+5000),(3330,low+33300)]
 boxes=[make(n,7,m,d,x)[0]for d,x in dset]
 print(m,'P',round(p,7),'other',[round(v,5)for v in boxes],'A',round(A,7),'U',round(float(upper),7),'gap',round(float(A-upper),7),flush=True)
for m in map(int,sys.argv[1:]):test(m)

