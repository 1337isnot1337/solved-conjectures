from stgrid import *
def gain(q,d=.51627):
 return int((q*d+(2./3*(1-2*d*d)*(1-3*q*q))**.5)*100000)/100000
def build(q,d):
 for k in [1,7]:glist[k]=d
 glist[2]=q
 glist[4]=gain(q,d)
 z=Solve()
 return z
if __name__=='__main__':
 for q,d in [(.51627,.51627),(.518,.516),(.520,.516),(.518,.52),(.518,.513)]:
  z=build(q,d)
  print('g',glist,flush=True)
  for box in [(730,740,2660,2680),(700,800,2600,2750),(650,950,2600,3000),(500,950,2800,3300)]:
   ok,w,us,obj,k=z.box(box,np.array([.052,.015,.888]))
   print(box,ok,w.round(5),round(obj,6),k,[(x[2].i,x[2].j,x[3],round(y,3)) for x,y in us],flush=True)
