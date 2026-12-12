from hdrive import *
def analy(tree='h7.tree'):
 for ty in [1,0]:
  X,s=mat(make(contract(root())[1]),ty,'bsegza',debug=True)
  nms=[k+'.'+str(i)for k,u in s.items()for i in range(len(u))]
  lines=[t for l in open(tree) if isinstance(t:=json.loads(l),list) and t[0]==ty]
  freq=Counter(k for z in lines for k in set(nms[j].split('.')[0].lstrip('-')for j in z[1::2]))
  print(ty,len(lines),freq)
  print(['%s:%d'%(nms[j],y)for j,y in zip(lines[-1][1::2],lines[-1][2::2])])
analy()
