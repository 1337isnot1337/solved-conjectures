exec(open("gram.py").read().split("fam=[]")[0])
g=nx.Graph(); ids=range(1,2**q)
g.add_nodes_from(ids)
g.add_edges_from((i,j) for i in ids for j in range(1,i) if i&j)
seen=set();fam=[]
for C in nx.find_cliques(g):
 C=sorted(C,key=lambda x:(x.bit_count(),x))
 if tuple(C) in seen:continue
 orb={i:i for i in C}
 def root(i):
  while orb[i]!=i:i=orb[i]
  return i
 for perm in itertools.permutations(range(q)):
  p=[sum(1<<perm[k] for k in range(q) if j>>k&1) for j in C]
  seen.add(tuple(sorted(p,key=lambda x:(x.bit_count(),x))))
  if set(C)==set(p):
   for i,j in zip(C,p):orb[root(i)]=root(j)
 R=sorted({root(i) for i in C});orbs=[[i for i in C if root(i)==a] for a in R]
 r=len(R)
 t=np.zeros((q+len(rels),r,r))
 for h,oh in enumerate(orbs):
  a=oh[0].bit_count()
  t[a-1,h,h]=1
  for k,ok in enumerate(orbs):
   b=ok[0].bit_count()
   if a>b: continue
   for i in oh:
    for j in ok:
     d=(i&j).bit_count()
     if i==j or d>dmax:continue
     n=q+rels.index((a,b,d))
     p=sqrt(comb(q,b)/comb(q,a))/(comb(a,d)*comb(q-a,b-d)*sqrt(len(oh)*len(ok)))
     t[n,h,k]+=p/2;t[n,k,h]+=p/2
 fam.append((C,orbs,t))
print('full',len(fam),len(seen),flush=True)
