from setup7 import *
from small_components import connected
from fractions import Fraction as F
def reg(n,m,q):
 z=n-q;k=n//2;W=comb(n,2)
 base=W-3*k*z+3*comb(z,2)
 lo=max(0,q*max(0,q-k-1),comb(q,2)-z*(q//2),base-z*((z-1)//2))
 hi=min(q*((q-1)//2),base,comb(q,2)-z*max(0,q-k))
 return (max(0,(lo+2)//3,lo-W+m,m-3*k*z), min(comb(q,3),hi,m-(W-hi+2)//3))
def analyze(n,h):
 k=n//2;W=comb(n,2);t=(n-h)//3
 folder=base/f's{n}_{h}_{W}'
 def tab(q):
  loc=folder/f'root-{q}.txt'
  if loc.exists():return [tuple(map(int,l.split()[1:])) for l in loc.read_text().splitlines()]
  folder.mkdir(exist_ok=True)
  loc.write_bytes(subprocess.check_output(list(map(str,(avoid,n,1,q,'--design',W//3,W,h)))))
  return tab(q)
 G={q:tab(q)for q in range(h,n+1,3)}
 coeff={}
 for j in range(3,t+1):
  c=connected(j,(1,)if j%2 else (),True)
  coeff[j]=F(n*comb(t,j)*c*df(n+1-3*j-j%2),df(n+1))
 vals={}
 for m in range(W//3,W+1):
  def cap(q):
   l,u=reg(n,m,q)
   return max(b for a,b in G[q][l:u+1]if a<=b)
  a=G[n][m][0]
  c=10*n*comb(k,3)-(height(n,m)+1)//2
  s=F(c*t*(t-1),comb(n,3)*comb(n-3,3))*cap(n-6)
  z=sum(coeff[j]*cap(n-3*j)for j in coeff)
  vals[m]=a-s-z
  if m in [W,W-1,W-10,850,650,500,W//3] and n==45:print('lower',h,m,[round(float(g)*1e-8,6)for g in (a,s,z,vals[m])],flush=True)
 return vals
if __name__=='__main__':
 n=int(sys.argv[1])
 for h in map(int,sys.argv[2:]):
  d=analyze(n,h)
  Path(f'l{n}_{h}.tsv').write_text(''.join(f'{m} {int(v*10000)}\n'for m,v in d.items()))

