from ring import *
def txt(p):return ','.join(''.join('abcdefghijk'[x] for x in y) for y in p)
def tripsets():
 for k in [5,7,9,11]:
  for sub in it.combinations(range(n),k):
   for p in noncross(sub):
    if sum(len(x)==3 for x in p)!=1:continue
    T=[x for x in p if len(x)==3][0]
    for t in eqs(p):yield T,tuple(x for x in p if len(x)==2),t
def poss(w):
 d=defaultdict(list)
 for T,Q,t in tripsets():
  r={int(w[x])^b for x,b in t if x<n}
  if len(r)==1:d[T].append((Q,t,list(r)[0]^dict(t)[n]))
 return d
for w in ['01100110010','01111100000']:
 d=poss(w)
 print(w,len(d),flush=True)
 l=[]
 for T,S in d.items():
  for A,a,v in S:
   for B,b,y in S:
    if v<=y:continue
    P=set(A)|set(B)|{T}
    if sum(map(len,P))!=len(set(sum(tuple(P),()))):continue
    if tuple(sorted(P)) not in noncross(tuple(sorted(sum(tuple(P),())))):continue
    l.append((len(P),txt(P),txt([T]),txt(A),a,txt(B),b))
 print('found',len(l),flush=True)
 for m in sorted(l)[:5]:print(m,flush=True)
