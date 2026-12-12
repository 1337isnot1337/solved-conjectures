import numpy as np
m=np.array([.42727843,.24709063,.07094347,.25468746])
W=np.array([[0,1,.43512057,1],[1,0,1,0],[.43512057,1,0,0],[1,0,0,.15052429]])
p=np.linalg.solve(W,np.ones(4));r=1/sum(p);p*=r;D=W@m;y=1.4638772269613;u=y/3;tau=(r-.5)/(r-u);nu=p+(m-p)/tau;q=W@nu;b=q@nu;h=tau*nu/m
for s in 'm W p r D tau nu q b h'.split():print(s,globals()[s])
print('1-r',1-r,'2r-1',2*r-1,'t',nu/p,'lambda',(1-tau)/tau)
