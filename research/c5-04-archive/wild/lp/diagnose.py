from joint import *
from scipy.special import comb
def diag(x):
 m=round(x[1]*220);b=round(x[2]*462)
 eq,ie,cls,deg=constraints(m,b,21);nv=N+len(cls)+len(deg)
 setup_joint(cls,nv)
 for g in [True,False,None]:
  base=1-x[1] if g is True else x[1] if g is False else 1
  mom=np.zeros((4,4,4))
  for k in range(4):
   for a in range(4):
    for c in range(4):
     mask=(a<<1)+(c<<3)
     z=x[W[k][mask]]
     z1=x[W[k][mask|1]]
     mom[k,a,c]=(z-z1 if g is True else z1 if g is False else z)/base
  t=np.array([1,-1,-1,1])
  print(g,'size',np.round(84*mom[3,0],3),'mean',round(84*mom[3,0]@t,3))
  print('densities',np.round(t@mom@t,5))
  print('eig')
  for d in range(4):
   co=np.array([sum(math.comb(3-d,j-d)*math.comb(9-j-d,3-j)*math.comb(j,k)*(-1)**(j-k) for j in range(max(k,d),4)) for k in range(4)])
   G=(mom*co[:,None,None]).sum(axis=0)
   print(d,np.round(np.linalg.eigvalsh(G),4),np.round(t@G@t*(math.comb(9,d)-comb(9,d-1)),3))
  print('D-10g',round((t@mom[0]@t)*1680-840*t@mom[3]@t,4))
 print('F pair sq',x[3]*5940+3*m,'B co-marked', np.round(x[8:11],5))
if __name__=='__main__':diag(np.load(sys.argv[1]))
