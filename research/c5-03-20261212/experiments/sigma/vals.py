from testbad import *
for K in (10,11,12,13,14,15,16,17):
 for C in [.27,.32,.38,.45]:
  data=[]
  for i in range(688,723):
   t=i/1000
   b=max(bad(t,C*10/K,d,w) for d,w in [(1,1),(3,1),(7,1),(8,1),(2,1.24),(4,1.24),(6,1.16)])
   for j in range(130,230,3):
    c=j/1000
    u,v,_,_=test(t,r=1/(1+t),c=c,C=C,k=K)
    data.append((max(b,u,v),t,c,b,u,v))
  print(K,C,' '.join(str(round(x,6)) for x in min(data)))
