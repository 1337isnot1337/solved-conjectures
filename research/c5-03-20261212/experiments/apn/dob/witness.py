for m,poly in [(1,37),(2,1033)]:
 q=1<<m; Q=q**5; exp=[1]
 for _ in range(Q-1):
  v=exp[-1]*2;exp.append(v^poly if v>=Q else v)
 assert exp[-1]==1 and set(exp)==set(range(1,Q))
 f=[0]*Q;d=q**4+q**3+q**2+q-1
 for i,x in enumerate(exp[:-1]):f[x]=exp[i*d%(Q-1)]
 Ks=[0]+sorted(exp[:Q-1:(Q-1)//(q-1)])
 print(q,Ks)
 for a in [0,1]:
  for b in Ks:
   if a==b:continue
   found=False
   for limit in [5,16,32,64,128,256,512,1024]:
    for x in range(min(Q,limit)):
     if found:break
     for y in range(x+1,min(Q,limit)):
      z=x^y^a
      if z>y and f[x]^f[y]^f[z]==b:
       print(a,b,x,y,z,':',f[x],f[y],f[z]);found=True;break
    if found:break
   assert found
