from lc import *
def conv(m):
 d=generate(m)
 n=d['n'];q=n+1;a=d['a'];lg=d['lg'];G=d['G'];psi=d['psi'];chi=d['chi'];mul=d['mul'];iv=d['iv'];ch=d['ch']
 x=np.arange(q)
 def fa(f):return (psi[mul(x[:,None],x)]@f)
 E=np.zeros(q,dtype=complex)
 E[1:]=d['es']/G
 T=np.zeros(q,dtype=int)
 T[1:]=d['corr']-1
 A=T[mul(x,iv(x^1))]
 A[0]=A[1]=-1
 R=(ch(x*(0)+1))
 Q=E[mul(x,iv(x^1))]
 K=ch(x)*ch(x^1)
 print(m,A[:16],(ch(x^x[:,None]).conj()@K)[:16].round(1),flush=True)
 return locals()
if __name__=='__main__':
 for m in [4,6,8]:
  d=conv(m);globals().update({k:d[k] for k in ['q','n','G','Q','fa','K','ch','x','A','psi','E','T']})
  for f in [E,Q]:
   out=[]
   for a,b in [(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1),(1,1),(-1,-1)]:
    z=fa(f*(np.ones(q) if a==0 else (ch(x) if a==1 else ch(x).conj()))*(np.ones(q) if b==0 else (ch(x^1) if b==1 else ch(x^1).conj())))
    v=(2*z.imag/np.sqrt(3)).round().astype(int)
    u=(z.real+v/2).round().astype(int)
    out.append((int(np.gcd.reduce(np.hstack((u,v)))),int(np.sum((u==0)&(v==0))),int((abs(z)/q).max())))
   print(m,out,flush=True)
