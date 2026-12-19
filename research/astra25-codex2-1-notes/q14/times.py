exec(open('survey.py').read().split('for t in')[0])
pairs={k:{}for k in range(501)}
for u in adj:
 for v,k in adj[u].items():pairs[k][u]=v
for k in [100,104,128,150]:
 print("k",k)
 w=[(u,pairs[k][u])for u in sorted(pairs[k]) if u<500 and u%2]
 print(' '.join(f"{u}:{v}"for u,v in w[:91]))
