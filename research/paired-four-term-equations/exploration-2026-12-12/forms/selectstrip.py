from runpy import run_path
p='check_strips.py'
M=run_path(p)
s=open(p).read()
D=M['DATA']
for l in [5,6,13,14,15]:
 old=D[l]
 r,a,b,c,d,k=old
 if l<7:trials=[(t,a,b,c,d,k)for t in ((5800,5825,5850,5875,5900)if l==5 else (6150,6175,6200))]
 else:trials=[(r,A,(A*17)//10,c,d,k)for A in range(round(7800/(l+2)**2),max(2,a-20),-1)]
 for t in trials:
  D[l]=t
  try:v=M['verify'](l)
  except ArithmeticError as ex:
   print(l,t,str(ex),flush=True)
   continue
  print(l,t,'OK',v,flush=True)
  s=s.replace(str(old),str(t));break
 else:raise ArithmeticError(l)
open(p,'w').write(s)
