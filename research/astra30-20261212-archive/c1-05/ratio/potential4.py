from gra4 import *
tar=1/7
pairs=[(3,12),(5,10),(6,9)]
Q4=[sorted(a+b) for a,b in combinations(pairs,2)]
def weights(values,lower=None,upper=None):
 lo=lower or {};hi=upper or {}
 req={}
 for i,j in E:
  p=hi.get((i,j),1)
  if p<=0:continue
  p=np.minimum(p,2-2**.5)
  k=2*np.sqrt(values[i]*values[j])
  req[(i,j)]=1-k/max(.5,p) if k<=2-2**.5 else 0
 return req
def square(p,h,x,detail=0):
 S=Q4[0]
 vals=np.full(16,tar)
 for i in range(1,16):
  if i in S: vals[i]+=x*(tar-(2*p-h)/4)
  elif i in P:vals[i]+=x*(tar-(1-p)/4)
  else:vals[i]+=x*(tar-(1-p)/2)
 if vals.min()<=0:return -1.
 hi={e: p for e in B if set(e)<=set(S)}
 for e in B:
  if len(set(e)&set(S))==1:hi[e]=.5
 req=weights(vals,upper=hi)
 hi[X[0]]=.5
 return go(weights(vals,upper=hi),detail).x[-1]
def star(p,h,d,x,a,detail=0):
 vals=np.full(16,tar)
 vals[15]+=x*(tar-(p*(1-a)-a*h))
 vals[P]+=x*(tar-(p*a-d*(1-a)/4))
 for i in D+Q:
  l=i.bit_count()*(1-a)/4
  y=np.linspace(-1,1,201)
  v=np.max(a*y+l*np.min(np.array([np.ones_like(y),1-p-y,1-2*p+h-2*y,(1-2*p+d-y)/2]),axis=0))
  vals[i]+=x*(tar-v)
 if vals.min()<=0:return -1.
 hi={e:p for e in X}
 for e in B:hi[e]=.5
 return go(weights(vals,upper=hi),detail).x[-1]
if __name__=='__main__':
 for p in [.54,.56,.57,.586,.6,.62,.65,.68,.7,.72]:
  h=max((k*k*p-1)/(k*(k-1)) for k in [2,3,4,5])
  ans=max((square(p,h,x),x) for x in [.015,.03,.05,.08,.12,.18,.25,.36])
  ans2=max((star(p,h,h,x,a),x,a) for x in [.02,.04,.08,.15,.3] for a in [.25,.3,.34,.4])
  print(p,round(h,4),ans,ans2,flush=True)
