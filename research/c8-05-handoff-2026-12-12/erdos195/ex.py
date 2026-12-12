def go(r=-1,k=1,T=22,b=30000,flip=0):
 L=[0]+[(-2 if r<0 else 2)**j for j in range(k)]
 h={x:i for i,x in enumerate(L)};best=(0,0);path=[];states=0;reach={}
 def ok(x):
  return not any(h.get(2*y-x,T+1)<i and 2*x-y not in h for i,y in enumerate(L))
 def rec(e,o):
  nonlocal best,path,states
  if states>=b:return
  states+=1
  key=(min(e,o),e+o)
  reach.setdefault((e,o),0);reach[e,o]+=1
  if key>best:best=key;path=L.copy()
  if e+o>=T:return
  xs=[2*r*L[e],1-2*L[o]]
  if e>o or (e==o and flip):xs.reverse()
  for x in xs:
   if not ok(x):continue
   h[x]=len(L);L.append(x)
   rec(e+int(x%2==0),o+x%2)
   del h[x];L.pop()
 if ok(-1):
  h[-1]=len(L);L.append(-1);rec(k,2)
 print(r,k,states,best,path[:28],max(((o,e) for e,o in reach),default=None),flush=True)
if __name__=='__main__':
 go(1,1,38);
 for k in range(1,15):go(-1,k,32,3000)
