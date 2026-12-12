from ss import *
T=np.fromfile('danger.npy',offset=128,dtype=np.int64)
R=np.load('plus.npy')
if __name__=='__main__':
 s=np.fromfile('allsix.scores',dtype=np.float64)
 v=np.fromfile('allsix.dual',dtype=np.float64)
 mask=(R[X]>0).all(axis=1)
 bad=(T[X]==0).any(axis=1)
 print('resid fractions',np.array([v[mask].sum(),v[bad].sum(),v.sum()]))
 for i in np.argsort(-v)[:6]:print(X[i],round(float(s[i]),5),mask[i],bad[i])
 P=np.bincount(X.ravel(),weights=np.repeat(v,6),minlength=6222)
 print('reach nonW',sum((P>.001)&(R==0)),sum((P>.001)&(T==0)),'bad',np.argsort(-P*(T==0))[:11])
 np.save('s6proj',P)
