from lc import *
def em(z):
 return np.column_stack([(z.real+z.imag/3**0.5).round().astype('i8'),(2*z.imag/3**0.5).round().astype('i8')])
data=[]
for m in [2,4,6,8,10]:
 d=generate(m);globals().update({k:d[k] for k in ['n','q','G','a','lg','L','iv','corr','root','es','psi','chi','mul']})
 U=lg[a^1];V=(U-np.arange(n))%n;A=corr-1;B=A[U];D=A[V]
 assert max(abs((root+G+q*chi[V]*B)[1:]))<0.1
 mat=np.column_stack([np.full(n,m),np.full(n,G),np.arange(n),np.arange(n)%3,U%3,A,B,D,psi[a],psi[iv(a)],psi[iv(1^a)],em(es/G),em((q-L)/G)])
 data.extend(mat[1:])
 print(m,"twprod",[(np.dot(A[1:],x[1:]*chi[V[1:]])).round(3) for x in [B,D,np.ones(n)]],flush=True)
np.savetxt('ereg.txt',data,fmt='%d')
