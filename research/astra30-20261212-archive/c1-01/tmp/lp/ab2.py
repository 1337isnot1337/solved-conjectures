from ablation import *
for h in [2]:
 for o in ['','kkt','Yt Ytl','Yt Ytl Zt kkt pr costmin','nd avg qv','kkt avg qv nd Ytl','Yt','Ytl','pr','vt anch','pr kkt avg qv nd costmin Ytl Zt','nd Yt Ytl pr costmin Zt','Y Zv nd qv vt tv','Y Zv nd qv vt tv pr kkt costmin Zt','avg kkt pr costmin Zt Yt Ytl qv nd Y Zv tv vt']:
  f=grid(h,n=1)
  param=dict(par);param.update(H=h,s=.095,T=4.4128)
  param['anchor']={len(f)-1:(None,.3)}
  prob=mk(**param,f=f)
  lp,(a,j,c),tr,q1,pr=prob
  drop(lp,set(o.split()))
  print(o or 'full',end=' ',flush=True)
  X,res,rs=solve(prob,[])
