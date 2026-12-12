from phase3 import *
def test(q):
 u,g,f,B,b=setup(q,.2486,.3197,2)
 m=len(u);i=np.arange(m)
 z=(i[:,None]*i[None,:]%q)/q
 J=-(1.-2.*np.minimum(z,1-z))*u
 C=np.vstack([B,J[1:]]);h=np.r_[b,-.08*np.ones(m-1)]
 def test(d=None):
  A=C;x=h;l=(q+3)//4
  if d is not None:
   A=np.vstack([A,f+np.roll(f,-d,axis=0)])
   x=np.r_[x,np.ones(q)];l=d
  r=linprog(J[1],A_ub=A,b_ub=x,bounds=[(0,int(a>=l))for a in i],method='highs-ds',options={'threads':1})
  return -r.fun if r.success else -1
 if test()<=.08000001:return
 v=[test(d) for d in range((q+3)//4,(q+2)//3)]
 if v and max(v)>.08000001:return max(v),np.argmax(v)+(q+3)//4
if __name__=='__main__':
 for q in range(4,245):
  t=test(q)
  if t:print(q,t,flush=True)
