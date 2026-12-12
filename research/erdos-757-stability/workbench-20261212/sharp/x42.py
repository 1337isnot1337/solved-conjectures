from wprobe import *
for n,m,t,H in cases11():
 if n!=21:continue
 B=tuple(sum(1<<i for i in e) for e in H);D=degree(B)
 print('degrees',Counter(D.values()),'critical',all(covers(B[:i]+B[i+1:])[0]==t-1 for i in range(len(B))))
 print('pairs',[(a.bit_length()-1,b.bit_length()-1,D[a],D[b])for a,b in combinations(D,2) if incompatible(B,a,b)])
 print('leaf edge',[sorted(x.bit_length()-1 for x in bits(e)) for e in B if any(D[p]==1 for p in bits(e))])
 covers.cache_clear()
