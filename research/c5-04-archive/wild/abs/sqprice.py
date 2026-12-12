from rev import *
class SQ(Count):
 def __init__(self,n,m,E):
  super().__init__(n,m,E)
  self.ty=rtensor(n,E)[2]
  self.kk=np.array([ty[1:].count(2)for ty in self.ty])
 def psi1(self,j,weight):
  n=self.n;t=n//3;M=n-1;k=n//2-1
  w=M*k
  L=w-(3*self.m-self.w)/n
  p=j%2;b=(3*j-p)//2
  V=L+weight*(w-8*self.w/(3*n)*self.kk-L)
  r2=comb(b,2)/comb(k,2);r3=comb(b,3)/comb(k,3)
  can=((M-3)*V*r3+((3+3*p)*V-L)*(r2-r3))/M
  return can/comb(3*j,3)*(M*comb(k,b)*pp(j)*pp(t-j)/pp(t))
 def pair(self):
  U=self.zero
  for i in range(2,self.E+1):
   for r in range(2,self.E+1):
    for l in range(min(i,r)):
     k=self.t-i-r+l
     U=U+self.bound(i,r,l,e=1)*(1+marked(k,k)/self.env(k))/2
  return U
 def interior(self,j,d,r,l):
  q=j-l
  a=self.bound(j,r,l)
  if not q:return 0,a
  if l==1:
   return j*marked(j-1,j-2)*ya(self.n,self.t-j,r)*self.env(self.t-j-r+1),self.zero
  A=self.bound(j,r,l,d=1)*marked(q-1,q-1)
  B=a*marked(q,q)
  return 0,A if self.mx(A)<self.mx(B) else B
 def estimate(self):
  t=self.t;E=self.E
  tot=self.pair()
  tot=tot+2*comb(t,E)*marked(t,t-E)
  pr=self.zero;su=self.zero
  des=[]
  for j in range(2,t-E):
   yy=[(l,*self.interior(j,0,r,l))for r in range(2,E+1)for l in range(1,min(j,r)+1)]
   vals=[]
   for d in range(1,j+1):
    c=marked(j-1,d-1)*self.env(t-j)
    rem=self.zero
    for l,y,w in yy:
     f=1-comb(j-l,d)/comb(j,d)
     c+=f*y;rem=rem+f*w
    vals.append((self.mx(rem+c*self.psi1(j,0)),d,c,rem))
   v,d,c,rem=min(vals,key=lambda row:row[0])
   des.append(d)
   pr=pr+c*self.psi1(j,0)
   su=su+c*(self.psi1(j,1)-self.psi1(j,0))
   tot=tot+rem
  return (*min((self.mx(tot+pr+k*su/100),k)for k in range(101)),des)
if __name__=='__main__':
 n=43
 for m in (630,780,903,450,680,700,720,750,810,600,560):
  C=SQ(n,m,3)
  p,d=lower(n,m,3,0,data(n,m,0))
  b,k,ds=C.estimate()
  print(m,'budget',round(2*p-d,6),'B',round(b,6),'net',round(2*p-d-b,6),'k',k,ds,flush=True)

