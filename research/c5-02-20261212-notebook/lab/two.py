from gates import *
def cross(x,y,a,b):
 if x>y:x,y=y,x
 return (x<a<y)!=(x<b<y)
def valid(S):
 try:m,L,B=med(S)
 except AssertionError:return False
 return sum(cross(*e,*f) for e,f in it.combinations(m,2))==55
if __name__=='__main__':
 for d in range(1,6):
  print(d,[(k,[l for l in range(2,11) if not valid({0:[k],d:[l]})]) for k in range(2,11)])
 for z in reps:
  P=g(z);I=sorted(sum(P,()));print(z)
  for i,j in it.combinations(I,2):
   bad=[]
   for k,l in it.product(range(2,11),repeat=2):
    S={i:[k],j:[l]}
    if not valid(S):continue
    for a,b in it.product((1,10),repeat=2):
     H={i:a,j:b}
     if feasible({i:[k]},P,H) and feasible({j:[l]},P,H) and not feasible(S,P,H):
      bad.append((k if a==1 else -k,l if b==1 else -l))
   if bad:print(' '.join(map(chr,[97+i,97+j])),bad[:10],len(bad))
