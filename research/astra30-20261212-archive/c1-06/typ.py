from sat1 import *
def types(n,E,x,y):
 k,F=expand(n,E,[(x,y)])
 s,H=base(k,F)
 interest=[H[i][j] for i in range(n,k) for j in range(n)]
 N=0
 while s.solve():
  m=set(s.get_model())
  if N<32:print(' '.join(''.join('abcdefgABCDEFGKLMNOP'[j] for j in range(n) if H[i][j] in m) for i in range(n,k)))
  s.add_clause([-v if v in m else v for v in interest])
  N+=1
  if N>10000:break
 print(N)
if __name__=='__main__':
 types(11,C+arm(0,7)+arm(0,9),7,9)
 types(15,Xcase(),1,7)

