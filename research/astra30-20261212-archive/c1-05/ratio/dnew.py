exec(open('rneed.py').read().split('for i in range(q):')[0])
def ct(a,b,d):return (1-gain(a,b,d))/sqrt(H[a-1]*H[b-1])
def req(a,b,d,p):
 g=gain(a,b,d);f=p+np.maximum(0,c-8*c**2*(1-p))
 return np.maximum(0,(p-g*f-3/7)/(sqrt(2*l[a-1,b-1]*l[b-1,a-1])))
c=sqrt(2)-1
q0=1-1/(8*c)
def edges(a,b,d):
 return (req(a,b,d,q0),req(a,b,d,1))
def lower(a,b,d,s):
 return req(a,b,d,(s+1)/2)
def orbs(a,side):
 i=2**a-1
 k=0 if side==0 else a
 J=[j for j in range(1,2**q) if i!=j and j&(1<<k) and (i&j) and req(a,j.bit_count(),(i&j).bit_count(),1)>.00001]
 # include any positive needed only low
 labels=sorted(set((j.bit_count(),(i&j).bit_count()) for j in J))
 js=[[j for j in J if (j.bit_count(),(i&j).bit_count())==(b,d)] for b,d in labels]
 counts=np.zeros((len(js),len(js),q+1))
 for r,R in enumerate(js):
  for t,T in enumerate(js):
   for j in T:
    if j!=R[0]:
     counts[r,t,(R[0]&j).bit_count()]+=(len(R)/len(T))**.5
 return labels,counts
def dcalc(h,A1,A2,C,sset,mode=0):
 s=sset[sset<=min(h,1)+1.e-7]
 def pt(a,b,d,ratio):
  val=lower(a,b,d,s);hi=np.minimum(h,1+s)
  hj=np.array([1+2*s-hi,1+s])
  hi2=ratio*np.sqrt(2*(1+s)/hi)*val
  lo=2*max(ratio*ratio,1.)*val**2/hi
  z=np.stack([lo,hi2])
  slack=np.stack([np.zeros(len(s)),np.minimum(1+s-hi2,1.6*hi2)])
  return np.tile(s,2),np.sqrt(z.ravel()),np.sqrt(np.maximum(1e-12,slack)).ravel()
 u,B,D=pt(*A1);v,E,F=pt(*A2)
 N=(u[:,None]+v)/2
 N=np.maximum(N,1+2*N-h)
 ql=(B[:,None]*E-C*N)/(D[:,None]*F)
 return ql.max()
def evalspec(a,side,sset,hs,rat,cut=-1):
 labels,counts=orbs(a,side)
 r=len(labels);B=np.zeros((r,r));hi=-100
 if r==0:return []
 for h in [1]:
  for i,(b,d) in enumerate(labels):
   for j,(b1,d1) in enumerate(labels[:i+1]):
    B[i,j]=B[j,i]=sum(num*max([cut]+[dcalc(h,(a,b,d,rat(a,b,d)),(a,b1,d1,rat(a,b1,d1)),ct(b,b1,k),sset) for h in hs]) for k,num in enumerate(counts[i,j]) if num>0)
  w,y=np.linalg.eigh(B)
  if w[-1]>hi: hi=w[-1];ans=(a,side,round(h,4),round(hi,5),[(lab,float(round(abs(t),3)))for lab,t in zip(labels,y[:,-1]) if abs(t)>.16])
 return ans
sset=np.unique(np.r_[np.arange(.05,1.,.05),2*q0-1,.99,1.])
hs=np.r_[np.arange(.05,2.0,.05),1+sset,2.]
if __name__=='__main__':
 for a in range(1,q+1):
  for side in range(1):
   print(evalspec(a,side,sset,hs,lambda a,b,d:(.96 if a==2 and b>=3 else (1/.96 if b==2 and a>=3 else 1)),0),flush=True)
