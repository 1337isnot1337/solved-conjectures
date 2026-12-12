from thin import *
@cache
def allrows(n,e):
 exec(original.replace('((1,) if size == 1 else ())',f'({tuple(range(1,e+1))} if size == 1 else ())'),cm.__dict__)
 return cm.profiles(n,2)
def counts(n,m,h):
 w=comb(n,2)
 return w if h==(1,1) else (3*m-w if h in ((1,0),(0,1)) else (n-6)*m+w)
def dual(n,m):
 k=n//2;w=comb(n,2)
 cells,R=cm.signatures(2)
 T=[((a,i),(b,j),r)for (_,a,b,i,r,j),ends in R]
 layers=sorted({a for a,b,r in T})
 H=[];v=[];E=[];z=[]
 def ub(val,fun):
  row=[fun(a,b,r)for a,b,r in T]
  if any(row):
   import linecache,inspect
   l=inspect.currentframe().f_back
   print(len(H),l.f_locals.get("A"),l.f_locals.get("j"),linecache.getline("plp.py",l.f_lineno-3).strip(),val);H.append(row);v.append(val)
 def eq(fun):
  row=[fun(a,b,r)for a,b,r in T]
  if any(row):E.append(row);z.append(0)
 for A in layers:
  for B in layers:
   if A>=B:continue
   for j in range(4):eq(lambda a,b,r:int((a,b,r)==(A,B,j))-int((a,b,r)==(B,A,j)))
 for f,c in [(lambda a,b,r:a[0],3),(lambda a,b,r:a[1],3),(lambda a,b,r:r,9)]:eq(lambda a,b,r:n*f(a,b,r)-c)
 ub(n*min(m*(m-1),m*(m+8)-9*m*m/n),lambda a,b,r:1)
 for A in layers:
  f=counts(n,m,A);root,s=A;u=3-root-2*s;rem=k-u-s
  for j in range(0,u+1):
   ub(f*comb(u,j)*[m-1,3*k,3,1][j],lambda a,b,r:comb(r,j)*(a==A))
   ub(f*comb(u,j)*[3*k,3,1,0][j],lambda a,b,r:comb(r,j)*(a==A)*b[0])
  ub(f*rem,lambda a,b,r:(a==A)*(b==(1,1)))
  ub(f*2*k,lambda a,b,r:(a==A)*(b==(1,0)))
  ub(f*2*rem,lambda a,b,r:(a==A)*(b==(0,1)))
  if A==(0,1):
   ub(f*k,lambda a,b,r:(a==A)*(b==A)*r)
 return np.array(H),np.array(v),np.array(E),np.array(z),T
@cache
def MM(n,m,e):
 p1,loads,l,p=metrics(n,e)
 y=allrows(n,e)
 H,v,E,z,T=dual(n,m)
 res={}
 for j,mass,pair in loads:
  vals=np.array([float(row.get((j,2),0))for row in y.values()])
  assert len(vals)==len(T)
  fit=opt.linprog(-vals*1e6,A_ub=H,b_ub=v,A_eq=E,b_eq=z,options={'threads':1})
  if not fit.success:raise ArithmeticError(fit.message)
  res[j]=-fit.fun*1e-6*float(p)
 return res
def disp(n,m,e):
 p1,loads,l,p=metrics(n,e)
 W=MM(n,m,e)
 for j,mass,pair in loads:
  a=sum(counts(n,m,(r,i))*row.get((j,1),0)*l for (_,r,i),row in p1.items())
  b=pair*min(m*(m-1),m*(m+8)-9*m*m/n)
  print(j,'hit1',round(float(a/mass),4),'pair',round(float(b/mass),4),'newpair',round(float(W[j]/mass),4),'gain',round(float(max(a-.5*W[j]-a/j,0))/2,6))
if __name__=='__main__':disp(43,903,3)


dual(43,700)
