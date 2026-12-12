exec(open('survey.py').read().split('for t in')[0])
for i in range(200,300,2):
 print(i,'M' if i<p[i]else 'u',''.join(' '*0 + (' 'if j not in adj[i] else '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZZzzzzzzzzzz'[adj[i][j]//8]) for j in range(101,450,4)))
