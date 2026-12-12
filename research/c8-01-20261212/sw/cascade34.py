from core import *
import sys
def ker(Q0,B):
 if not B:return ()
 m=len(B)
 Q=[r for r in Q0 if any(dot(r,x) for x in B)]
 if not Q:return B
 if m==1:return ()
 R=M([[dot(r,x) for x in B] for r in Q]);Y,d=R.nullspace()
 return tuple(tuple(sum(int(Y[i,j])*B[i][k] for i in range(m)) for k in range(len(B[0]))) for j in range(d))
def signature(q,signs):
 return tuple(x for x in signs if dot(q,x))
def new(g,valid,k):
 n=len(g)
 for cols in it.combinations_with_replacement(valid,k):
  for pattern in it.product((0,1),repeat=k*(k-1)//2):
   b=plus(g,cols,pattern)
   if any(not any(y) for y in b[-k:]):continue
   yield b,cols,pattern
def go(g,es,valid,sigs,path,depth,kmax,C):
 n=len(g)
 B=dict(eigen(g))
 F={e:z for e,V in B.items() if (z:=ker(valid,V))}
 if any(len(F[e])!=1 for e in es):
  C['prune']+=1;return
 for e in F.keys()-es:
  new=[x for x in sigs if any(dot(x,y) for y in F[e])]
  if len(new)==len(sigs):continue
  if not new:
   print('PENDING',path,g,es,e,B,F,flush=True);C['WIN']+=1;return
  if len(F[e])==1:es=es|{e};sigs=new
 C[(n,len(sigs),'base' if all(len(B[e])==1 for e in es) else 'needed')]+=1
 if depth==0:return
 for k in range(1,kmax+1):
  allsigns=[x+y for x in sigs for y in it.product((1,-1),repeat=k)]
  VV=[x+y for x in valid for y in it.product((0,1),repeat=k)]
  for b,cols,pat in newb(g,valid,k):
   C['tried']+=1
   E=dict(eigen(b))
   for e,qs in E.items():
    if e in es or len(qs)!=1:continue
    q,=qs
    if not any(q[n:]):continue
    W=signature(q,allsigns)
    if len(W)*4>len(allsigns)*3:continue
    hist=path+[(e,tuple(''.join(map(str,z)) for z in cols),pat,q)]
    if not W:
     print('POSSIBLE',hist,b,es,e,E,flush=True);C['win']+=1;continue
    F1=[x for x in VV if not dot(x,q)]
    if len(F1)<=1:continue
    if depth>=4 or n>=10:print('branch',hist,len(F1),'next',len(W),flush=True)
    go(b,es|{e},F1,W,hist,depth-1,kmax,C)
newb=new
if __name__=='__main__':
 es={0,-1,1};g=G0
 M1={e:vs[0] for e,vs in eigen(g) if e in es}
 valid=[r for r in it.product((0,1),repeat=len(g)) if all(dot(r,v)==0 for v in M1.values())]
 sigs=[(1,)+s for s in it.product((1,-1),repeat=len(g)-1) if all(dot((1,)+s,v) for v in M1.values())]
 C=Counter()
 go(g,es,valid,sigs,[],int(sys.argv[1]),int(sys.argv[2]),C)
 print(C)
