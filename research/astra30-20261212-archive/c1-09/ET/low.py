from pairs import *
CPath=[4,2,0,1,5]; R=[CPath[i:i+2] for i in range(4)]
def between(u,v):
 return {c for c in C if all(any(c in D[a,b]for b in v)for a in u) and all(any(c in D[a,b]for a in u)for b in v)}
for i in range(4):
 print(i,R[i], [key(between(R[i],v))for v in R])
for i,j in combinations_with_replacement(range(4),2) if False else product(range(4),repeat=2):
 if i>j:continue
 print(i,j,[(c,''.join(str(int(c in D[a,b])) for a in R[i]for b in R[j]))for c in between(R[i],R[j])])
