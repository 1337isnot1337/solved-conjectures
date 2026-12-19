p={}
for line in open('p500'):
 i,j=map(int,line.split()[:2]);p[i]=j;p[j]=i
h={i:min(i,v)for i,v in p.items()}
adj={i:{}for i in p}
for line in open("pairs"):
 i,j,k=map(int,line.split())
 if i in adj:adj[i][j]=k
 if j in adj:adj[j][i]=k
for t in [1,2,3,6,7,9,10,12,13,14,17,19,21,25,40,50,71,99,117,140,156,169,186,201]:
 v=p[t]
 if v<t: continue
 low=[w for w in range(t,500,2) if w<p[w]]
 up=[w for w in range(1+t%2,500,2)if p[w]<w]
 nb=[w for w in low if w in adj[v]]
 print(t,v,len(nb),len(adj[v])-len(nb),[w for w in low if t<=w<max(nb)and w not in nb][:6],max(nb),'highrange',max([p[w]for w in adj[v]if w in p and w>p[w]]or[0]))
for u in [99,117,140,149,181,200,240,311,360,460]:
 v=p[u]
 if v<u:continue
 print("L",u,v,"misses along H", ''.join('.' if p[m] in adj[u]else 'X'for m in range(1+((u+1)%2),u+1,2)if m<p[m]))
for t in [117,149,181]:
 v=p[t]
 if v<t:continue
 print("H",t,v,"edges by k",''.join(('U'if p[w]<w else 'l')if w in p else '?'for w,k in sorted(adj[v].items(),key=lambda x:x[1])))
 print("L vs t",''.join('.' if m in adj[v]else 'X'for m in range(t,500,2)if m<p[m]))
