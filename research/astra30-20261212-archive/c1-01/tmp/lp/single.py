from pr4 import *
def pt(x):
 l,k,d,A,h,C,o=x
 v=l/k; J=1/3-2*A-d; al=1/3-o
 ar=np.array([[l,v,d,J,C,h,al,0]])
 z=pricecheck(ar)
 a=z['cmin'][0];ar[0,-1]=a
 z=pricecheck(ar,2)
 print(np.round(ar[0],9))
 print(' '.join(k+'='+str(round(z[k][0],9))for k in 'rho eta Delta cmin cr M L G J slope ps pvmin Gslack qmin need ad high low skip mov pairs'.split()))
 print(' '.join(k+'='+str(round(v[0],9))for k,v in z['tests'].items()))
 return z
if __name__=='__main__':
 z=pt([1.454309,1.013467,.03455705,.0035596,gam,.0381148,.00000161])
 for x in ['p3fine']:
  import re
  a0=[np.array([float(u)for u in re.findall(r'\d+\.\d+',l)]).reshape(-1,2).mean(1)for l in open(x)if l.startswith(' [')]
  print(a0[:1])

