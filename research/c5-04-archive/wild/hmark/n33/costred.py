from collections import defaultdict
import pickle
costs=defaultdict(set)
for row in open('costraw'):
 b,k,r,m,d=map(int,row.split())
 if k==40 and b==40 and r==0:continue
 # if k=40 parity has been ruled out, nonparity b=40 requires r>=10
 if b==40:r=max(r,10)
 if b!=28:r=max(r,10)
 if b==42:costs[b].add((0,231,126))
 if b==46:costs[b].add((0,225,2))
 costs[b].add((r,m,d))
result={}
for b,v in sorted(costs.items()):
 nm=[]
 for p in sorted(v):
  if not any(z[1]<=p[1]and z[2]<=p[2]for z in nm):nm.append(p)
 print(b,len(v),len(nm),nm[:6])
 result[b]=nm
pickle.dump(result,open('costsR.pkl','wb'))
