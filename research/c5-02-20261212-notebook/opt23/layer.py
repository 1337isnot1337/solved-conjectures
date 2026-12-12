from phase import *
def phaseband(p=.29,t=.36,m=.08,q=500,detail=False,layer=1):
 z=np.arange(q//2+1)/q
 w=np.where((z==0)|(z==.5),1.,2.)/(p*q)
 D=np.arange(1,min(19,len(z)))
 F=np.cos(2*np.pi*D[:,None]*z[None,:])
 floors=2*m/p-1
 Y=np.array([1.-4.*np.minimum((k*z)%1,(-k*z)%1) for k in D])
 A=[F,-Y,-F+F[0]]
 b=[[t]*len(D),[-floors]*len(D),[0.]*len(D)]
 if layer:
  k=(z>=1/3)+2*((z>=.25)&(z<1/3))
  A.append(k[None,:]);b.append([(1/3+3/q)/p])
 if layer>=2:
  for u in np.linspace(0.,.08,18):
   y=1/3+u
   stop=min(.5,1-2*(1/3-u))
   k=(z>=1/3)&(z<=stop)
   A.append((k+2*((z>=1/3-u)&(z<1/3)))[None,:]);b.append([(2*(stop-1/3)+3/q)/p])
 if layer>=3:
  # for any interval [u,v] in [0,.25], complement sums [2u,2v], combined masses
  for u in np.arange(0.,.26,.01):
   for v in np.arange(u+.01,.251,.01):
    k=(z>=2*u)&(z<=2*v)
    A.append((k+2*((z>=u)&(z<=v)))[None,:]);b.append([(4*(v-u)+5/q)/p])
 r=linprog(F[0],A_ub=np.vstack(A),b_ub=np.concatenate(b),A_eq=np.ones((1,len(z))),b_eq=[1.],bounds=list(zip(w*0.,w)),method='highs',options={'threads':1})
 if r.success:
  if detail:
   print((F@r.x)[:7].round(3))
   x=np.where(r.x>1.e-6)[0]
   print([(z[a[0]],z[a[-1]],round(r.x[a].sum(),3))for a in np.split(x,np.where(np.diff(x)!=1)[0]+1)])
  return -r.fun
 return -1
if __name__=='__main__':
 for p in [.2486,.26,.27,.28,.29,.3,.31,.317]:
  print(p,[round(phaseband(p,t=.45,layer=l,q=750),4) for l in range(4)],flush=True)
 phaseband(.29,t=.45,q=1200,layer=3,detail=True)
