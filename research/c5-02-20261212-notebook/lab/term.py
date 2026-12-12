from survivors import *
def routes(S,P,z):
 T=[p for p in P if len(p)==3]
 Q=[p for p in P if len(p)==2]
 star,rank,phase,good=form(S);n=len(star)
 centers=set(range(n,n+len(T)))
 R=sorted(sum(P,()),key=rank.get);L=len(R);ranks=[phase[x] for x in R];ii=[rank[x] for x in R]
 arcs=[(R[i-1],R[i],(ranks[i]-ranks[i-1]+11*(ii[i]<ii[i-1]))%2) for i in range(L)]
 A=[(x,y,0) for x,y in Q]+[(n+j,x,0) for j,p in enumerate(T) for x in p]
 omit=(L+len(T)-4)//2
 for I in miss(L,omit):
  B=(set(R)|centers)-{x for i in I for x in arcs[i][:2]}
  t=test(A+[arc for i,arc in enumerate(arcs) if i not in I],B)
  if not t or len({int(z[i])^b for i,b in t})!=1:continue
  E=A[:]
  for i in range(L):
   if i in I:continue
   x=R[i-1]
   while x!=R[i]:
    y=star[(rank[x]+1)%n]
    E.append((x,y,int(phase[x]!=phase[y])));x=y
  adj=defaultdict(list)
  for a,b,c in E:
   adj[a].append(b);adj[b].append(a)
  paths=[]
  for x in sorted(B):
   for y in adj[x]:
    u=[x,y]
    while u[-1] not in B:u.append(next(q for q in adj[u[-1]] if q!=u[-2]))
    if u[0]<u[-1]:paths.append(u)
  yield ' '.join(''.join('abcdefghijklmnop'[x] if x<n else 'z' for x in v) for v in sorted(paths))
def f(u):return ' '.join(''.join('abcdefghijklm'[x] for x in v) for v in u)
for j in [1,2,4,5,6]:
 S,w,R=inputs[j]; star,rank,phase,good=form(S);n=len(star)
 print('CASE',j,S,w,R,'star',f([star]))
 if j==2:
  Q=((0, 4), (1, 2), (5, 7), (9, 12))
  print(f(Q),list(routes(S,Q,w)))
  continue
 d=ast.literal_eval(open('cores5' if j in [4,5] else f'residual{j}').read())
 for v,(T,A,B,u,a,b) in d.items():
  if w!=''.join(map(str,v)) and w!=''.join(str(1-t) for t in v):continue
  print('T=',f([T]),'Q=',f(sorted(set(A)|set(B))),'u=',f([(u,)]))
  for c in '01':
   print(c,[r for q in (A,B) for r in routes(S,[T]+list(q),w+c)])
