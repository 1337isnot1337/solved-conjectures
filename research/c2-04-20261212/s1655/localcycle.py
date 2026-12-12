from cyclecover import *
def costs(L,p):
 f,g,sign=cals(L)
 dm=[D(z)[0] for z in L]
 S=np.array([p[:,u]+p[:,v]-f[:,i] for i,(u,v) in enumerate(P)])
 gaps={}
 for u,w,v in I.product(range(9),repeat=3):
  x=Pc[tuple(sorted((u,w)))]
  y=Pc[tuple(sorted((w,v)))]
  par=int((sign[x]>0)^(sign[y]>0))^1
  a=f[:,x]+f[:,y]
  gaps[u,w,v]=np.array([np.array([d[E[u][1],E[w][a0]]+d[E[w][1-a0],E[v][par]]+d[E[u][0],E[w][b]]+d[E[w][1-b],E[v][1-par]] for d in dm])-a for a0,b in I.product(range(2),repeat=2)])
 return S,gaps,sign
def runlocal(L,C=None,limit=50):
 if C is None:C=list(cycles(L,3))
 lp=lpsetC(L,C)
 p=lp.x[:len(L)*9].reshape((len(L),9))
 S,gaps,sign=costs(L,p)
 pc=lambda x,y:Pc[tuple(sorted((x,y)))]
 path=Counter();tries=Counter();bad=[];kmax=0
 def walk(seq,arcs,acc,odd,gg):
  if len(bad)>=limit:return
  h,a=seq[:2];u,v=seq[-2:]
  path[len(seq)]+=1
  for w in range(h,9):
   if (v,w)<(h,a):continue
   finish=(v,w)==(h,a)
   if finish and (not odd or len(arcs)<3):continue
   if not finish and (v,w) in arcs and len(arcs)>=3:continue
   e=pc(v,w)
   extra=gaps[u,v,w]
   b=acc if finish else acc+S[e]
   g2=np.vstack((gg,extra))
   if np.any(np.all(g2<=b+1.e-6,axis=1)):continue
   if finish:
    tries[len(seq)-1]+=1
    z=linprog(np.ones(len(g2)),A_ub=g2.T,b_ub=b,A_eq=np.ones((1,len(g2))),b_eq=[1],options={'threads':1})
    if not z.success:bad.append(tuple(seq[:-1]))
   else:walk(seq+[w],arcs+[(v,w)],b,odd^(sign[e]>0),g2)
 for u,v in I.combinations_with_replacement(range(9),2):
  if u==v:continue
  e=pc(u,v)
  walk([u,v],[(u,v)],S[e],sign[e]>0,np.empty((0,len(L))))
 return path,tries,bad
if __name__=='__main__':
 for k,L in enumerate(reduce_fan()):
  if k not in (25,26,28,37,38):continue
  print(k,runlocal(L,limit=4),flush=True)
