from g import mex
M=[list(map(int,z.split()))for z in open('fast.out')]
q={2};ever=set()
A=[row[k-1]for k,row in enumerate(M)if k]
for k,row in enumerate(M):
 basic=q|set(A[:k])
 r=mex(basic)
 B=mex(basic|set(row))
 lo=min(row[k:]);i=row.index(lo,k)+1
 sz=sum(1 for x in range(2*k+2) if x in row[k:])
 below=min((s for s in row[k:]if s not in q),default=99999)
 sc=len(set(A[:k])&q)
 if k<=30 or k%10==0 or r!=B or lo<r:
  print(k,'r',r,'B',B,'min',lo,'at',i,'new',below,'2k',sz,'both',sc,'nmiss',sum(x not in row for x in range(5*k)))
 q.add(B)
ever=set(A)
print('missing',sorted(set(range(255))-q-set(A)))
