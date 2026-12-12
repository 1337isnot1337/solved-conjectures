from uscalar import *
ar=np.loadtxt("last-gscan")
L=[]
for xx in ar:
 p=params(xx[:6])
 k,r,M,lo,b,C,T,d,a=[p[q]for q in 'k r M L b C T d a'.split()]
 f=b-k*r+(k*r-lo)*M-(1-lo-k*(1-r))*lo
 L.append([p['H'],f])
L=np.array(L);w=L[:,1]>-1e-8
print('remain',sum(w),sum((L[:,0]>3)&w),np.round(np.quantile(L[:,1],[0,.1,.5,.9,1]),6),flush=True)
print(np.round(np.c_[ar[w,:5],L[w]][:8],6))
