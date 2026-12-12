from ablation import *
def trial(h=2,s=.095,tmax=4.4128,al=.3,n=1,omit=[]):
 f=grid(h,n=n);param=dict(par);param.update(H=h,s=s,T=tmax)
 param['anchor']={len(f)-1:(None,al)}
 prob=mk(**param,f=f)
 lp,(a,j,c),tr,q1,pr=prob
 drop(lp,set(omit))
 X,res,rs=solve(prob,[],bounds=True)
 return str(rs.status)
if __name__=='__main__':
 z="pr kkt avg qv nd costmin Ytl Zt".split()
 for k in "pahi alphalo alphahi z0 Zv zero vt anch sy tv edge total sum marg Y Yt".split():
  r=trial(omit=z+[k])
  print(k,r,flush=True)
  if r=='PrimalInfeasible':z.append(k)
 print('drop',z)
