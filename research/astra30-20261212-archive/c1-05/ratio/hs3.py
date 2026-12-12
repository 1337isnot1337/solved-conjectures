import itertools
def stcheck(u,v):
 ans=[]
 for i in range(int(.50*u),int(1.10*u)):
  l,h=i/u,(i+1)/u
  a=min(1,(1+l)/2)
  A=min(1,(1+h)/2)
  for j in range(int(.75*v),int(A*v)+1):
   g,G=j/v,(j+1)/v
   m=(1+(.75+3*a)/2)/9
   r=[g]+[max(g,(.75+(k-1)*a-G)/(k-1)) for k in (2,3,4)]
   M=1/3
   M=(1+sum(p/(4*p-1-h) for p in r))/(7+sum(1/(4*p-1-h) for p in r))
   if M*4>1+h:print('bad');return
   for k in [2,3]:
    for y in [1,-10]+[x for u1 in r[:k] for x in [-u1,h-u1,h/2-u1,1-u1,(1+h)/2-u1]]:
     ans.append((m-y-sum((max((p-M)/2*w,(p-m)/(4*p-1-h)*w)) for p in r[:k] for w in [min(1,1-p-y,1-2*p+h-2*y)]),i,j,k,y))
 print(u,v,min(ans))
for u,v in itertools.product([10,20,40,50,100],[20,40,100]):stcheck(u,v)
