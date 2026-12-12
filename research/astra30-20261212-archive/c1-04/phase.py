from zerocheck import matrix
c=matrix(9253,6)
for x in [2,3]:
 N=[i for i in range(6) if c[i][x]+c[x][i]==1]
 for t in [0,1,4,5]:
  print(x,t,'c',c[t][x],min(c[t][s]+c[s][x] for s in N),'l',2-min(c[x][s]+c[s][t] for s in N))
