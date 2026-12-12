def dfs(R,S,T=200,cap=300000):
 L=[0,1]; h={0:0,1:1}; visits=[0]*(T+1); biggest=[];paths=[]
 def rec(e,o):
  nonlocal biggest
  if sum(visits)>=cap:return
  visits[e+o]+=1
  if len(L)>len(biggest):biggest=L.copy()
  if e+o>=T:
   if len(paths)<2:paths.append(L.copy())
   return
  for x in [2*R*L[e],1+2*S*L[o]]:
   if x in h:continue
   if any(h.get(2*y-x,T+2)<i and 2*x-y not in h for i,y in enumerate(L)):continue
   h[x]=len(L);L.append(x)
   rec(e+int(x%2==0),o+x%2)
   del h[x];L.pop()
 rec(1,1)
 print(R,S,'max',len(biggest),'visits',sum(visits),'sample',biggest[:34],'branches',visits[:21])
if __name__=='__main__':
 for R in (1,-1):dfs(R,-1)
