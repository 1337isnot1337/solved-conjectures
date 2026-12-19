p={}
for r in open("pc"):
 i,j=map(int,r.split()[:2]);p[i]=j;p[j]=i
stats=[[[] for j in range(2)] for i in range(80)]
g={};ee={}
for r in open("ce"):
 i,j,k=map(int,r.split())
 if k and k>=1400 and k<=1500 and i<2.4*k:
  stats[int((i/k-1)*50+1e-6)][int(j>2.572*k)].append((j/k,i/k))
  if k==1500:g[i]=j
 if i==3900:ee[j]=k
for a,(s,t) in enumerate(stats):
 if not s and not t:continue
 def desc(v):
  if not v:return ""
  w=[x for x,y in v]
  return "%d %0.3f..%0.3f(%0.3f)"%(len(w),min(w),max(w),sum(w)/len(w))
 print("%.2f"%(1+.02*a),round(len(s)/(len(s)+len(t)),2),desc(t),desc(s))
print("sample lower ",' '.join(f'{i}:{j}'for i,j in list(g.items())[::11]))
print("k by v", ' '.join(f'{i}:{j}'for i,j in list(ee.items())[::16]))
