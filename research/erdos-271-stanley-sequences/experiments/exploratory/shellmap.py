from itertools import combinations
def fs(Z,D,b):
 blocked={2*y-x-b for x in Z for y in D if 2*y-x>=b}
 out=[]
 for d in range(b):
  if d not in blocked:
   blocked.update(2*d-x for x in out)
   out.append(d)
 return tuple(out)
def apfree(b,root=True):
 def walk(d,k):
  yield d
  forbidden={2*y-x for x in d for y in d if x<y}
  for i in range(k,b):
   if i not in forbidden:yield from walk(d+(i,),i+1)
 return walk((0,),1) if root else walk((),0)
if __name__=='__main__':
 for b in range(2,18):
  states={tuple(y for y in d if 2*y>=b) for d in apfree(b,False)}
  for z in apfree(b):
   seen=set()
   for d in states:
    path={}
    while d not in seen and d not in path:
     path[d]=len(path);d=tuple(x for x in fs(z,d,b) if 2*x>=b)
    if d in path and len(path)-path[d]>1:
     print('cycle',b,z,list(path)[path[d]:],flush=True)
     break
    seen.update(path)
   else:continue
   break
  else:print('no cycles',b,flush=True)
