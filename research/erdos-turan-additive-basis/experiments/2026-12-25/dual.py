from sdp import *
N=3
pairs=[(i,d-i)for d in range(N+1)for i in range(d+1) if i<=d-i]
pos=[(i,j) for i in range(N+1) for j in range(i,N+1-i)]
def entry(i,j,k,l,m,sign):
 return coeff(i,l,j,k).get(m,0)+sign*coeff(i,k,j,l).get(m,0) if i!=j else coeff(i,l,j,k).get(m,0)
def mat(sign):
 rows=[(i,j)for i,j in pairs if sign==1 or i<j]
 M=np.array([[[entry(i,j,k,l,m,sign) for i,j in rows]for k,l in rows]for m in pos],dtype=object)
 for j,(k,l) in enumerate(rows):
  if k!=l:
   for i,(a,b) in enumerate(rows):
    if a==b:M[:,j,i]*=2
    else:M[:,j,i]*=2
 return M
# symmetry normalized lag sums
A=mat(1);B=mat(-1)
w=np.array([poch(F(1,2),i)/fac(i)*(i==j) for i,j in pairs])
if __name__=='__main__':
 print(pos,pairs,w)
 print(np.max(np.abs(A-A.transpose(0,2,1))))
 C=cp.Variable((6,6),symmetric=True);D=cp.Variable((4,4),symmetric=True)
 eps=cp.Variable()
 con=[C>>eps*np.eye(6),D>>eps*np.eye(4),cp.sum(cp.multiply(C,np.outer(w,w).astype(float)))==1]
 for i in range(len(pos)):
  con.append(cp.sum(cp.multiply(C,A[i].astype(float)))+cp.sum(cp.multiply(D,B[i].astype(float)))==(.92 if not i else 0))
 prob=cp.Problem(cp.Maximize(eps),con);print(prob.solve(solver='CLARABEL'))
 print(C.value,D.value)
 np.savez('dual.npz',C=C.value,D=D.value)
