from penalty import *
p=Problem(sys.argv[1]);x=np.load('p'+sys.argv[1]+'.npy')/p.xscale
W=np.load('ww.npy'); y=x.copy()
for v in W:
 y+=max(0,-(y[v>0]/v[v>0]).min())*v
print('mass',x.sum(),y.sum(),(x<0).sum(),y.min(),y.max(),'rel',p.t@y/y.sum())
print('loc',(p.M@x/x[p.Z].sum()).round(5),'res',abs(p.A@x).max()/x[p.Z].sum())
print('top',[(round(float(x[i]/x[p.Z].sum()),5),''.join(map(str,p.X[i])))for i in np.argsort(-abs(x)*p.Z)[:20]])
print('alts',[(round(float(x[i]/x[p.Z].sum()),5),''.join(map(str,p.X[i])))for i in np.argsort(-abs(x)*p.t)[:20]])
