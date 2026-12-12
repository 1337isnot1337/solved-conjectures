import ast
s=open('try_del.txt').read().split('FOUND ')[1].splitlines()
n=int(s[0].split()[0])
d=[list(map(int,v)) for v in s[1:n+1]]
A=sorted(ast.literal_eval(s[n+1]))
vs=range(n);B=set(vs)-set(A)
for i in vs:
 t=(i+1)%n
 print('A' if i in A else 'B',i,'nb',*[j for j in vs if d[i][j]+d[j][i]==1],' <',*[j for j in vs if d[i][j]==0 and d[j][i]==2],'T',t,'via',*[j for j in vs if d[i][j]==0 and d[t][j]==0 and d[j][t]==1])
