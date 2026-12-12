from check_forty_two import *
seen=set()
C=Counter()
for H in trees():
    if H in seen:continue
    seen.add(H)
    d=degree(H)
    C[sum(d[x]==1 for x in d)]+=1
print(len(seen),C)
