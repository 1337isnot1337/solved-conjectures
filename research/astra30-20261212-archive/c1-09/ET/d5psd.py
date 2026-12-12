from danger5 import *
At=sp.diags((E.power(2).sum(1).A1)**(-.5))@E
Mt=.055*M
sc=1/np.sqrt((At.power(2).sum(0)+Mt.power(2).sum(0)).A1)
At=At@sp.diags(sc);Mt=Mt@sp.diags(sc)
def solve(niter):
 a=np.zeros(E.shape[0]);h=np.zeros(M.shape[0])
 ap=a;hp=h
 start=time();mo=0;step=.1;cnt=0
 for i in range(1,niter+1):
  mo+=1;w=(mo-1)/(mo+2.)
  b=a+w*(a-ap);k=h+w*(h-hp)
  l=sc-At.T@b-Mt.T@k
  r=np.maximum(l,0)
  v=At@r;u=Mt@r
  step=min(.8,step*1.06)
  ap=a;hp=h
  while True:
   a=b+step*v;h=projected(k+step*u)
   dx=a-b;dy=h-k
   d=dx@dx+dy@dy
   t=np.maximum(l-At.T@dx-Mt.T@dy,0)
   gap=t@t-r@r+2*(dx@v+dy@u)
   if step*gap<=1.1*d+1.e-17:break
   step*=max(.25,min(.7,d/(gap*step)))
  if dx@(a-ap)+dy@(h-hp)<0:mo=0;cnt+=1
  if i in (1,5,10,25,50,100,200,400,750,niter) or i%500==0:
   g=(At.T@a+Mt.T@h)/sc
   print('it',i,round(time()-start,2),sum(g<0),np.round([np.linalg.norm(t),min(g),max(g),sum(g)/len(g),np.linalg.norm(h),step],5),cnt,flush=True)
   np.save('d5a',a);np.save('d5h',h);np.save('d5p',t*sc)
   if min(g)>.05:break
if __name__=='__main__':solve(3000)
