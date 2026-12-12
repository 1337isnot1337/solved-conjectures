from plp import *
n=43;m=700
H,v,E,z,T=dual(n,m)
y=allrows(n,3)
def pshort(X,r):
 return [(int(i),round(float(x),9))for i,x in enumerate(X)if abs(x)>1e-10]
print(len(H),len(E),len(T))
for j in range(3,9):
 vals=np.array([float(row.get((j,2),0))for row in y.values()])
 fit=opt.linprog(-vals*1e6,A_ub=H,b_ub=v,A_eq=E,b_eq=z,options={'threads':1})
 print(j,pshort(-fit.ineqlin.marginals/1e6,v),pshort(-fit.eqlin.marginals/1e6,z))
