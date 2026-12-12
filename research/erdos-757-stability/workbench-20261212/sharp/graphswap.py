from delta import *
from collections import defaultdict
def stats(H,T):
 d=degree(H)
 sig={}
 for v in d:
  p=sum((e&T).bit_count()==1 for e in H if e&v)
  t=sum((e&T).bit_count()==3 for e in H if e&v)
  if v&T:
   sig[v]=('T',d[v],p,t)
  else:
   q=sum(any(sum((g&T).bit_count()==1 for g in H if g&w)==1 for w in bits(e&T)) for e in H if e&v and (e&T).bit_count()==1)
   sig[v]=('I',d[v],d[v]-p,q)
 return sig
def info(H):
 t,C=covers(H)
 print(len(degree(H)),len(H),t,len(C),'critical',all(covers(tuple(g for g in H if g!=e))[0]<t for e in H), 'F',F(H),'Q8',twinF(H))
 Q=Counter(tuple(sorted(Counter([x[2:] for x in s.values() if x[0]=='T']).items())) for s in [stats(H,T) for T in C])
 print(Q.most_common(4))
 T=max(C,key=lambda t:sum(e&t==e for e in H))
 s=stats(H,T)
 print('T',label(T),'E3',sum(e&T==e for e in H))
 print(*[label(v)+'('+''.join(map(str,s[v][2:]))+')' for v in sorted(s) if v&T])
 print(*[label(v)+'('+''.join(map(str,s[v][2:]))+')' for v in sorted(s) if not v&T])
 print("1:",*[label(e&T)+':'+label(e^T&e)for e in H if (e&T).bit_count()==1])
 print("2:",*[label(e&T)+':'+label(e^T&e)for e in H if (e&T).bit_count()==2])
 print("3:",*[label(e)for e in H if e&T==e])
if __name__=='__main__':
 n=13;H=tuple(sum(1<<((i+r)%n) for r in [0,1,3]) for i in range(n))
 info(H)
 S=set()
 for n,m,t,A in cases11():
    if n not in (14,17) or 18*t-5*n-3*m<2 or twin(A) or max(map(len,[]),default=0):continue
    E=tuple(sorted(sum(1<<i for i in e) for e in A));d=degree(E)
    if max(d.values())>3:continue
    if n not in S:info(E);S.add(n)
    if len(S)==2:break
