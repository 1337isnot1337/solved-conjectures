from g4test import *
Cs=sorted(C)
def opts(H=.5123,L=.4575):
 for omit in ks():
  sol=go({ij:H if ij not in omit and ij not in X else L if ij in omit else ming for ij in E})
  num=np.zeros((16,len(Cs)),dtype=int)
  for z,(i,c) in zip(sol.x,K):num[i,Cs.index(C[c])]=int(10000*.99999*math.sqrt(max(0,z)))
  for i in P:num[i]=[10000 if i in S else 0 for S in Cs]
  yield omit,num,sol.x[-1]
if __name__=='__main__':
 for omit,num,r in opts(L=.458):
  print(omit, r)
  for w in P:
   num[15]=[4580 if w in S else 5123 if min(S) in P else 190 for S in Cs]
   g=num@num.T
   print(w,np.diag(g).max(),g[15,15],min(g[i,15] for i in D+Q),min(g[i,j] for i,j in E if (i,j) not in omit+X),min(g[i,j] for i,j in omit))
