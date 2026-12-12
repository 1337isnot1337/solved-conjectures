from b37 import *
def pd(C):
 n=C.n;t=C.t
 for r in range(2,C.E+1):
  for s in range(r,C.E+1):
   print(r,s,'tail', [round(C.mx(C.bound(r,s,l,e=1))/(1+(r==s)),6)for l in range(r)])
 print('ya',[(u,round(ya(n,u,2),4),round(ya(n,u,3),4))for u in range(6,t)])
if __name__=='__main__':
 C=run()
 pd(C)
