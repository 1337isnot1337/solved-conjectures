from setup import *
from p15 import rows,types
import highspy as highs
eq,ie,cls,n,sel=setup(True,4,0)
ys=np.array([[1,*rows(types[i])[:2]]for i in [0,3,4]])
ie+=[({0:-r[0],15:-r[1],14:-r[2]},0.)for r in np.linalg.inv(ys).T]
Aeq,de=mat(eq,n)
Aie,di=mat(ie,n)
c=np.zeros(n);c[N]=1.
print('matrix',Aeq.shape,Aeq.nnz,len(cls),time.process_time(),flush=True)
scale=np.array([.23**a*.105**b for a,b in zip(A,B)]+[1.]*len(cls))
A=sp.vstack((Aeq,Aie))@sp.diags(scale)
norm=np.sqrt(A.multiply(A).sum(axis=1)).A1
D=sp.diags(1/np.maximum(1.e-8,norm))
M=(D@A).tocsc();ub=D@np.r_[de,di]
lb=np.r_[ub[:len(de)],[-highs.kHighsInf]*len(di)]
sol=highs.Highs()
sol.setOptionValue('time_limit',600.);sol.setOptionValue('output_flag',True)
sol.setOptionValue('threads',1)
sol.setOptionValue('solver','ipm')
sol.setOptionValue('run_crossover','off')
sol.addRows(len(ub),lb,ub,0,[],[],[])
sol.addCols(n,c,np.zeros(n),np.full(n,highs.kHighsInf),M.nnz,M.indptr,M.indices,M.data)
sol.run()
print(sol.getModelStatus(),sol.getObjectiveValue(),time.process_time(),flush=True)
x=np.array(sol.getSolution().col_value)*scale
if len(x)==n:
 display(x,cls)
 print('res',max(abs(Aeq@x-de)),max(Aie@x-di),min(x))
 np.save('ipmall.npy',x)
