from ra import *
def red(m):
 d=rd(m)
 n=d["n"];q=n+1;G=d["G"];a=d["a"];lg=d["lg"];mul=d["mul"];iv=d["iv"];ch=d["ch"];psi=d["psi"];Ah=d['Ah'];cls=d['cls']
 k=np.arange(q);T=np.full(q,-1);T[d['X'][1:]]=Ah[1:]
 s=k[None,2:];t=k[2:,None];kt=mul(t,t^1);ks=mul(s,s^1)
 z=mul(t,iv(t^1));y=mul(s,iv(s^1))
 w=mul(mul(z,z),mul(kt,iv(ks)))
 wt=ch(mul(mul(z,y),kt^ks)).conj()
 D=wt*T[w]
 i=D.sum(axis=0);j=D.sum(axis=1)
 print('m',m,'sum',cls(i.sum()),'goal',G*(G-2)**2)
 for b in [i,j]:
  print('norm',round(sum(abs(b)**2)/q**3,5),'gcd',np.gcd.reduce(cls(b).ravel()))
 if q==16:print(np.column_stack([t,z,T[2:],cls(i),cls(j)]))
 return locals()
if __name__=='__main__':
 for m in (2,4,6,8,10):d=red(m)
