exec(open('survey.py').read().split("for t in")[0])
for v in [117,304,237,307,341,317]:
 print('v',v,p[v],"neighbors",len(adj[v]))
 print(' '.join(f'{u}{"l" if u<p.get(u,u) else "h"}:{k}' for u,k in sorted(adj[v].items())if u<500)[:1120])
