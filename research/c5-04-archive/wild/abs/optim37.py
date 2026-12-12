from b37 import *
def runx(n,m,e,q):
 tab=universal(n,m,n*(n-1)//6,n*(n-1)//2)
 C=SQ(n,m,e);u=n//3
 C.env=lambda k:min((1-q*m/comb(n,3))**k,max((v for _,v in tab[3*k]),default=0)/1e8) if k>0 else 1
 pre=2*comb(u,2*e)*marked(u,u-2*e)
 tot,p=[],C.pair()+pre
 for j in range(2,u-e):
  yy=[(l,*C.interior(j,0,r,l))for r in range(2,e+1)for l in range(1,min(j,r)+1)]
  jd=[]
  for d in range(1,j+1):
   c=marked(j-1,d-1)*C.env(u-j)
   rem=C.zero
   for l,y,w in yy:
    f=1-comb(j-l,d)/comb(j,d)
    c+=f*y;rem=rem+f*w
   jd.append((C.mx(rem+c*C.psi1(j,0)),d,c,rem))
  val,d,c,rem=min(jd,key=lambda s:s[0])
  tot.append(rem+c*C.psi1(j,.34))
 pr=C.mx(p)
 y=C.mx(tot[0])
 r=C.mx(sum(tot[1:]))
 print('eval',n,m,e,q,'pyr',[round(v,5)for v in [pr,y,r,C.mx(p+sum(tot))]],'j',[round(C.mx(v),4)for v in tot],'caps',[round(C.env(k),3)for k in range(4,11)],flush=True)
if __name__=='__main__':
 for m in (530,666,400):
  for q in (0,.5,1):runx(37,m,3,q)
