def edges(x):
 q=1
 while 2*q<=x:
  if not x&q:
   r=x%q
   yield from (2*x-b for b in range(r+q,(x+1)//2,2*q))
  q*=2
def go(x,limit=15000):
 todo=[x];par={x:None};mx=x
 while todo and mx<limit:
  t=todo.pop()
  for y in edges(t):
   if y not in par:
    par[y]=t;todo.append(y);mx=max(y,mx)
 w=[];v=mx
 while v is not None:w.append(v);v=par[v]
 return mx,len(par),w[::-1]
if __name__=='__main__':
 for i in range(2,80,2):
  mx,z,w=go(i);print(i,mx,z,len(w),w[:12]);
  if mx>15000:break
