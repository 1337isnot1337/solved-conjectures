exec(open('dnew.py').read().split('def dcalc')[0])
def maxds(a,side,tilt,ms=100,help=False):
 labels,counts=orbs(a,side)
 r=len(labels);B=np.zeros((r,r))
 if r==0:return []
 grid=np.unique(np.r_[np.arange(1,ms+1)/ms,2*q0-1,.9999])
 S=grid[:,None];T=grid[None,:]
 M=(S+T)/2
 def pt(b,d):
  ratio=tilt(a,b,d)
  z=lower(a,b,d,S);hi=1+np.minimum(S,M)
  v=ratio*np.sqrt(2*(1+S)/hi)*z
  u=2*max(ratio*ratio,1.)*z**2/hi
  slack=np.minimum(1+S-v,1.6*v)
  return np.sqrt(v),np.sqrt(u),np.sqrt(np.maximum(1e-12,slack))
 table=[pt(*lab) for lab in labels];worst=-1
 for i,(b,d) in enumerate(labels):
  p,u,e=table[i]
  for j,(b1,d1) in enumerate(labels[:i+1]):
   pt,ut,et=[m.T for m in table[j]]
   val=0
   for k,num in enumerate(counts[i,j]):
    if not num:continue
    C=ct(b,b1,k)
    single=np.maximum(np.maximum(p*ut,u*pt),u*ut)/M-C
    if single.max()>worst:
     worst=single.max();x,y=np.unravel_index(single.argmax(),single.shape)
     edge=((b,d,b1,d1,k),round(grid[x],4),round(grid[y],4))
    ql=max(0,((p*pt-C*M)/(e*et)).max())
    val+=num*ql
    if help and ql>1e-5: print(b,d,b1,d1,k,round(ql,5))
   B[i,j]=B[j,i]=val
 w,y=np.linalg.eigh(B)
 return (a,side,float(round(w[-1],4)),float(round(worst,5)),edge if worst>-.025 else '')
if __name__=='__main__':
 for d0 in [1,.99,.98,.97,.96]:
  print('tilt',d0)
  for a in (2,3,4):
   print(maxds(a,0,lambda a,b,d:(d0 if a==2 and b>=3 else (1/d0 if b==2 and a>=3 else 1)),60),flush=True)
