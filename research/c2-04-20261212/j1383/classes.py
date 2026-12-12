from hess2 import *
def transfer(i,j,l):
    return int(3*(term(i,j)-len(l)))
def ids():
 return [(i,j,l,w) for i,j,l,w in cases() if transfer(i,j,l)**1 >= -(0 if not term(i,i)*term(j,j) else 2)]
def process():
 lt=defaultdict(list)
 for i,j,l,w in ids():
  z=transfer(i,j,l)
  if z<=0: lt[i,j].append((l,z))
 import json
 json.dump([[i,j,v]for(i,j),v in lt.items()],open('cis','w'))
 print(len(lt),sum(map(len,lt.values())))
 for i in [0,1,2,10,13,14,15]:
  print(i,' '.join(f'{j}/'+','.join(str(z)+":"+"".join(map(str,l)) for l,z in lt[min(i,j),max(i,j)]) for j in range(len(H)) if lt[min(i,j),max(i,j)]))
if __name__=='__main__':process()
