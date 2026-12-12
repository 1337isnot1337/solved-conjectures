from tripgen import *
inputs=[]
for l in open('min.log').read().splitlines()[-16:]:
 z=l.split()
 if z[0]!='m':continue
 a=z[1:]
 S={i:[2*j+1 for j in range(1,5) if x[j-1]!=x[j]] for i,x in enumerate(a) if len(set(x))>1}
 w=''.join(x[::-1][0]+''.join(y for y,j in zip(x[-2::-1],x[::-1]) if y!=j) for x in a)
 R=[(2*i-1)%11 for i,x in enumerate(a) if x[-1]==a[(i+5)%11][0]]
 inputs.append((S,w,R))
if __name__=='__main__':
 for S,w,R in inputs:print(S,w,R)
 for m in [1,2,6]:
  S,u,r=inputs[m];print('test',S,u,r,flush=True)
  star,rank,phase,good=form(S);n=len(rank)
  found=False
  for k in range(4,n+1,2):
   for sub in it.combinations(range(n),k):
    for P in noncross(sub):
     if max(map(len,P))>2 or not good(P):continue
     for t in patterns(P,rank,phase):
      if len({int(u[i])^b for i,b in t})==1:
       print('already forbidden',S,P,t,flush=True);found=True;break
     if found:break
    if found:break
   if found:break
  if not found:
   print('pair ok',S,flush=True)
   d=make(S,[(u,[0,1,2])])
   open(f'residual{m}','w').write(repr(d))
