from itertools import product,permutations
import json
d=json.load(open('raw-series.json'))
assert d.pop('balance')==0 and not d.pop('4')
def key(t):return min(''.join(str(p[int(h)%3]+(int(h)//3)*3)for h in t)for p in permutations(range(3)))
z=d.pop('2')
for q in product('012345',repeat=5):
 t=''.join(q)
 if key(t)==t and t[0]+t[2:4] in ['342'] or key(t)==t and key(t[0]+t[2:4]) in z:
  d['double'][t]=d['double'].get(t,0)-z.get(key(t[0]+t[2:4]),0)
d['cube']=d.pop('3')
open('progression-weights.json','w').write('{\n'+',\n'.join('  "' + name + '": {\n' + ',\n'.join('    "' + k + '": '+str(v) for k,v in sorted(table.items()))+'\n  }' for name,table in d.items())+'\n}\n')
