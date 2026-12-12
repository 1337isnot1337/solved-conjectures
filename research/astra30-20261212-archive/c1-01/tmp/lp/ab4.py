from ablation import *
drop0="pr kkt avg qv nd costmin Ytl Zt pahi alphalo alphahi z0 Zv zero vt tv marg".split()
def setup(h=2,s=.095,tmax=4.4128,al=.30,n=1,omit=drop0,extra=()):
 f=grid(h,n=n);param=dict(par);param.update(H=h,s=s,T=tmax)
 param['anchor']={len(f)-1:(None,al)}
 prob=mk(**param,f=f)
 lp,(a,j,c),tr,q1,pr=prob
 drop(lp,set(omit))
 def category(key,row):
  name=key[0]
  if name=='Y':return name+str(key[2])
  if name=='Yt':return name+('Z' if key in lp.eq else 'k' if min(row.values())>-1.1 else 'T')
  if name in ('sum','edge','anch','sy','total'):return name+str(key[1])
 print('',end='')
 for rows in (lp.eq,lp.ub):
  for key in list(rows):
   if category(key,rows[key])in extra: del rows[key]
 lp.con('noop',[(a[-1],1)],2,ub=True)
 return prob
def trial(**kw):
 prob=setup(**kw)
 X,res,rs=solve(prob,[],bounds=True)
 return str(rs.status)
if __name__=='__main__':
 z=[]
 for key in 'sy0 sum0 sum2 edge0 edge2 anch1 total0 Ytk YtZ YtT sy1 sum1 sum3 edge1 edge3 anch3 Y0 Y1 total1'.split():
  r=trial(extra=z+[key])
  print(key,r,flush=True)
  if r=='PrimalInfeasible':z.append(key)
 print('drop',z)
