def scan(k,T,cap=600000):
 L=[0]+[(-2)**j for j in range(k)]; h={x:i for i,x in enumerate(L)};count=0;best=0;path=[];choices=[];winner=[];tall={}
 def ok(x):
  for i,y in enumerate(L):
   if h.get(2*y-x,T+1)<i and 2*x-y not in h:return False
  return True
 def rec(e,o):
  nonlocal best,path,count,winner
  if count>=cap:return
  count+=1
  if min(e,o)>best:
   best=min(e,o);path=L.copy();winner=choices.copy()
  if e+o>=T:
   tall[e]=tall.get(e,0)+1
   return
  xs=[-2*L[e],1-2*L[o]]
  if e>=o:xs.reverse()
  for x in xs:
   if not ok(x):continue
   h[x]=len(L);L.append(x);choices.append(x%2)
   rec(e+int(x%2==0),o+x%2)
   del h[x];L.pop();choices.pop()
 if ok(-1):
  h[-1]=len(L);L.append(-1);rec(k,2)
 print('k',k,'T',T,'visits',count,'best',best,'bits',''.join(map(str,winner)),'atcap',sorted(tall.items())[:15],flush=True)
if __name__=='__main__':
 for k in [3,4,5,6,2]:scan(k,64,50000)
