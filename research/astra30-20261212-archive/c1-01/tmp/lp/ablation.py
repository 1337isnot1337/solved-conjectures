from cs import *
def drop(lp,names):
 for rows in (lp.eq,lp.ub):
  for key in list(rows):
   if (key[0]if isinstance(key,tuple)else key) in names:del rows[key]
def trygrid(alpha=.30,fr=1,omit=[],n=1,mul=1,scale=None,opts=[]):
 f=grid(H,n=n);param=dict(par);param['T']*=fr
 if scale is not None:
  param['s']*=scale;param['T']=(3*param['b']-(param['b']+param['s']*(-1-H/3))-1)/(2*param['r']-1)*fr
 param['anchor']={len(f)-1:(None,alpha)}
 prob=mk(**param,f=f)
 lp,(a,j,c),tr,q1,pr=prob
 drop(lp,set(omit))
 print('trial',alpha,fr,omit,scale,end=' ',flush=True)
 X,res,res0=solve(prob,[])
 return X,res,res0
if __name__=='__main__':
 for omit in ('kkt','kkt pr costmin Zt Yt Ytl','avg qv','Ytl Yt','anch','vt','nd','avg kkt pr costmin Zt Yt Ytl qv','Y Zv nd qv vt tv'):
  trygrid(omit=omit.split())
 for fr in [.999,.99,.95,.9,.8,.7,.6,.5,.45,.405]:
  trygrid(fr=fr)
