from extension import *
def comp(X,Y):
 return [c for c in colors if all(allow[i][j][c] for i,j in zip(X,Y))]
T=W()
if __name__=='__main__':
 D=Counter()
 ex={}
 for row in rows(T):
  C=tuple(len(comp(row,s)) for s in T)
  d=min(sum(a!=b for a,b in zip(s,row)) for s in T)
  k=(d,tuple(sorted(C)))
  D[k]+=1;ex.setdefault(k,row)
 print('comp',len(D))
 print(*[(k,v,ex[k]) for k,v in D.most_common(12)],sep='\n')
 print('perms',sum(len(set(row))==6 for row in rows(T)))
 for row in (T[0],(0,)*6,(3,)*6):
  print(row, [comp(row,b) for b in T])
