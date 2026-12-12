from check_thirty_three import *
C=Counter()
for f,H in parts():
 if f!='Z':continue
 a=H[-2]&H[-1]
 if not a:continue
 for T in TENS:
    for K in first(T,H):
        d=degree(K); z,=[x for x in d if d[x]==1]
        P=list(pairs(K,boundary(K)))
        C['inputs']+=1
        C['spokes']+=sum(1 for a in P if z&a for b,c in combinations([p for p in P if not a&p],2)if not b&c)
 covers.cache_clear()
print(C,86656890+C['spokes'])
