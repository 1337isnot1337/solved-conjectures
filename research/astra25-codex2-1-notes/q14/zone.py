p={}
for row in open('pz'):
 i,j=map(int,row.split()[:2]);p[i]=j;p[j]=i
adj={i:{}for i in range(3900,4000)}
for line in open("zed"):
 i,j,k=map(int,line.split())
 if i in adj:adj[i][j]=k
 if j in adj:adj[j][i]=k
for h in (0,1):
 for v,nb in adj.items():
  if (v>p[v])!=h:continue
  if v>3930 and v%9:continue
  l=v-1;r=v+1
  while l in nb:l-=2
  while r in nb:r+=2
  pin=[t for w,t in nb.items()if l<w<r]
  out=[t for w,t in nb.items()if w<l or w>r]
  outb=[t for w,t in nb.items()if t>0 and w<l]
  print(v,p[v],l,r,round(v/l,4),round(r/v,4),"central",len(pin),max(pin),"outer",len(out),min(out),min(outb or[0]),"max",max(nb))
  if v==min(j for j in adj if (j>p[j])==h):
   nb0=sorted(nb.items())
   print("sample",' '.join(f"{u}:{t}"for u,t in nb0[::len(nb)//34]))
