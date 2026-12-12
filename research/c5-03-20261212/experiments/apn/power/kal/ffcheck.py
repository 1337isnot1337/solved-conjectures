from newff import *
for m in [2,4,6]:
 d=forms(m);globals().update(d)
 delta=np.arange(q)[None,:,None]
 W=sq(delta)^delta^h[:,None,None]
 Q=ch(mul(iv(delta),W))*ch(r^1).conj()[:,None,None];Q[1]=0
 H0=iv(mul((r^1)[:,None,None],(r^1)[:,None,None]^delta))
 K0=iv(mul(delta,W))
 z=X[None,None,:]
 H2=iv(mul((r^1)[:,None,None],r[:,None,None]^delta))
 M0=(Q*psi[mul((z^1),H0)^mul(z,K0)^mul(z^(z!=0)*a[lg[z]*((q)//2)%n],H2)]).sum(axis=1)
 M1=psi[v][:,None]*(ch(delta).conj()*psi[delta^mul(mul(Z[:,None,None],z),iv(delta))]).sum(axis=1)
 M1[1]=0
 F0=(J.T*M0).sum(axis=0)
 F1=(J.T*M1).sum(axis=0)
 print('check',m,'err',max(abs((F-F0+F1)[1:])),flush=True)
 for name,Y in zip(['F','F0','F1'],[F,F0,F1]):print(name,pair(Y[1:].sum()),pair(Y[1:]@A[1:]),'norm',round(abs(Y[1:]).dot(abs(Y[1:]))))
