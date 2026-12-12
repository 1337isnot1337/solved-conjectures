from ekernel import *
def validate():
 count=0
 tps=tuple(types(N//2))
 for i,p in enumerate(tps):
  a,b=[],[]
  for d in p:
   n=2*len(a)
   for j in range(d):
    a.append((1<<(n+2*j))+(1<<(n+2*j+1)))
    b.append((1<<(n+2*j+1))+(1<<(n+2*((j+1)%d))))
  def unions(v):
   lst=[0]
   for x in v:lst+= [t+x for t in lst]
   return lst
  z=Counter((s.bit_count(),t.bit_count(),(s&t).bit_count()) for s,t in product(unions(a),unions(b)))
  for s,t in product(range(0,N+1,2),repeat=2):
   for l,v in enumerate(joins(tps,s,t)[:,i]):
    assert v==z[s,t,l],(p,s,t,l,v,z[s,t,l])
    count+=1
 print("verified",N,"cyclic",len(tps),count,flush=True)
validate()

