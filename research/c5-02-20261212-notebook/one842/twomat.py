from subtypes import *
def twomat(F,n,k=2):
 N=2**n
 C=[i for i in range(N) if i.bit_count()>=2]
 with Solver('cadical195') as sat:
  for i in range(k):
   o=N*i
   for e in F:sat.add_clause([o+s for s in sub(e)])
   for e,f in combinations(C,2):
    if e&f in (e,f):
     sat.add_clause([-e-o,-f-o]);continue
    if (e&f).bit_count()==1:
     for j in range(k):
      if i!=j:sat.add_clause([-e-o,-f-j*N])
    for v in enum(e&f):sat.add_clause([-e-o,-f-o,*[o+s for s in sub((e|f)^v)]])
  if sat.solve():
   for i in range(k):print(*[word(e%N)for e in sat.get_model() if e//N==i and e%N in C])
  else:print('no')
for k in range(2,4):twomat(fano()+[7],7,k)
