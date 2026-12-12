import json,itertools,collections
for k,G in json.load(open('samples18.json')).items():
 n=len(G)
 print(k,collections.Counter(G[i][i] for i in range(n)),collections.Counter(tuple(sorted([G[i][j],G[i][k],G[j][k]]))for i,j,k in itertools.combinations(range(n),3) if len({G[i][j],G[i][k],G[j][k]})==3))
 print('bad',sum(a==b and a!=c and ((a<3 and c<3)or (a>=3 and c+3==a)) for i,j,k in itertools.product(range(n),repeat=3)for a,b,c in [(G[i][j],G[i][k],G[j][k])]))
