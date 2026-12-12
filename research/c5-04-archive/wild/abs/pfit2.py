from plp import *
n=43;m=700
H,v,E,z,T=dual(n,m)
y=allrows(n,3)
I=[0,5,7,13,14,17,18,19,20,21,22]
for j in range(3,9):
 vals=np.array([float(row.get((j,2),0))for row in y.values()])
 fit=opt.linprog(-vals*1e6,A_ub=H[I],b_ub=v[I],A_eq=E,b_eq=z,options={'threads':1})
 h=np.rint(-fit.ineqlin.marginals*1e4).astype(np.int64)
 q=np.rint(-fit.eqlin.marginals[-3:]*1e4).astype(np.int64)
 t=h@H[I]+q@E[-3:];t=np.array(t,dtype=np.int64)
 delta=max(int(np.ceil(vals[i]*1e10-0.5*(t[i]+t[T.index((b,a,r))])))for i,(a,b,r)in enumerate(T))
 h[0]+=max(0,delta+1)
 print('    (',', '.join(map(str,[*h,*q])), '),',sep='')

