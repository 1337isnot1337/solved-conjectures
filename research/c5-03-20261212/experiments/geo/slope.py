import math
def profile(a,p=3,kmax=60,stop=4000):
 # u_n=(z+n*d)*a^n inside p*b+(-1,1), z in p-1,p+1, d>0
 def clip(poly,i,t,h):
  pts=[]
  for k,(x,y) in enumerate(poly):
   v,w=poly[k-1]
   u=(x+i*y-t)*h
   l=(v+i*w-t)*h
   if u*l<0:
    c=u/(u-l);pts.append((x+c*(v-x),y+c*(w-y)))
   if u<=1e-10: pts.append((x,y))
  return pts
 P=[[(p-1.,0.),(p-1.,6.),(p+1.,6.),(p+1.,0.)]]
 for i in [*range(-15,0),*range(1,kmax+1)]:
  E=[]; q=a**i
  for poly in P:
   u=[(x+i*y)*q for x,y in poly]
   l,r=(0,0) if i<0 else (math.ceil((min(u)-1-1e-10)/p),math.floor((max(u)+1+1e-10)/p))
   for z in range(l,r+1):
    cut=clip(clip(poly,i,(p*z-1)/q,-1),i,(p*z+1)/q,1)
    if cut:E.append(cut)
  P=E
  if len(P)>stop or not P:return i,len(P)
 return kmax,len(P)
if __name__=='__main__':
 for i in [1.195,1.20,1.205,1.21,1.22,1.23,1.24,1.25,1.26,1.27,1.28,1.29,1.3,1.31,1.32,1.324,1.324718]:
  print(i,profile(i,3,40,300),flush=True)
