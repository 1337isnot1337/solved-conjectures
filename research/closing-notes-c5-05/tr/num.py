import mpmath as mp
import sys
sys.path.insert(0,'work/research/simon-tricomi-wronskian')
from probe import determinant_and_derivative as pair
mp.mp.dps=82
total=0
maxres=mp.mpf(0)
for n,bi,di in [(1,'0.2','0.3'),(2,'0.25','1.75'),(2,'0.25','1'),(3,'1','1'),(3,'1.25','1.75'),(4,'1.75','2'),(6,'2.25','3.25'),(6,'3.5','2.75'),(5,'4.1','0.32'),(5,'0.25','5'),(6,'0.8','6.23')]:
 b,d=mp.mpf(bi),mp.mpf(di)
 for z in map(mp.mpf,['0.02','1','13']):
  D,U=pair(n,b,d,z)
  E,V=pair(n-1,b,d+1,z)
  G,_=pair(n,b+1,d+1,z)
  a=d-n
  F=mp.det(mp.matrix([[mp.rf(a+1+j,i)*mp.hyperu(b-1,b-a-1-i-j,z) for j in range(n)] for i in range(n)]))
  R=z*(U*E-D*V)+b*D*E-b*a*F*G
  scale=b*D*E+abs(b*a*F*G)
  assert min(D,E,F,G)>0 and U<0 and V<0
  assert abs(R)<scale*mp.mpf('1e-48'),(n,d,b,z,R/scale)
  if a<=0:
   assert z*U/D<-b
  maxres=max(maxres,abs(R)/scale)
  total+=1
 print(n,bi,di,total,mp.nstr(maxres,4),flush=True)
