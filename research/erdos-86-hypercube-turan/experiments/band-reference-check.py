import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb,prod
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify_three_rank_bound import EDGES, cube_orbits, extension_flag

def tpl_edge(a,b):
    return tuple(sorted((a,b)))

models=[]
supports={}
for layer in range(3):
 for status in (0,1):
  slots=[]
  for down in (0,1):
   x=2 if down else 0
   y=x|1
   t=x^2; s=y^2
   root=(x,y)
   others=[(t,s),tpl_edge(x,t),tpl_edge(y,s)]
   offset=layer-x.bit_count()
   live=[]
   for flag in range(8):
    if status and flag==7:continue
    chosen={e for j,e in enumerate(others) if flag>>j&1}
    if not all(0<=offset+e[0].bit_count()<3 for e in chosen):continue
    if status:chosen.add(root)
    models.append(((F(1,2),F(1,2)),offset,chosen))
    live.append(flag+(0 if down else 8))
   slots+=live
  supports[layer,status]=set(slots)

for s in (1,2):
 for p,q in product(range(1,5),repeat=2):
  models.append(((F(p,10),F(q,10),F(10-p-q,10)),s-1,{(0,1),(1,3)}))
for s in (0,3):
 for p in range(1,5):
  models.append(((F(p,10),F(10-p,10)),0 if s==0 else 2,{(0,1)}))

rep={i:{m:r for r,orb in cube_orbits(i) for m in orb} for i in range(-2,3)}
law=defaultdict(Counter)
flag_vectors=defaultdict(set)
for blocks,offset,graph in models:
 for shift in range(-2,3):
  choices=[x for x in range(1<<len(blocks)) if (x.bit_count() ^ shift ^ offset)&1==0]
  for a in product(range(len(blocks)),repeat=3):
   weight=prod(blocks[t] for t in a)/len(choices)/len(models)
   for z in choices:
    projection=[z^__import__('functools').reduce(int.__xor__,(1<<a[j] for j in range(3) if v>>j&1),0) for v in range(8)]
    mask=0
    for j,(x,y) in enumerate(EDGES):
     axis=a[(x^y).bit_length()-1]
     layer=shift+x.bit_count()
     lo=projection[x]
     hi=projection[y]
     keep=0<=layer<3 and not lo>>axis&1 and layer==offset+lo.bit_count() and (lo,hi) in graph
     mask|=int(keep)<<j
    law[shift][rep[shift][mask]]+=weight
matrices={(s,k):[[F(0) for _ in range(16)] for _ in range(16)] for s in range(3) for k in (0,1)}
for shift,dist in law.items():
 assert sum(dist.values())==1
 for mask,mass in dist.items():
  for j,(x,y) in enumerate(EDGES):
   down=x.bit_count(); s=shift+down
   if not 0<=s<3:continue
   i=(x^y).bit_length()-1
   f,g=(extension_flag(mask,x,y,h) for h in range(3) if h!=i)
   A=matrices[s,(mask>>j)&1]
   weight=mass/(3*comb(2,down))/(1 if down==1 else 2)
   A[f][g]+=weight;A[g][f]+=weight
for key,A in matrices.items():
 rank=0
 for i,row in enumerate(A):
  pivot=row[i]
  assert pivot>=0
  if not pivot:
   assert not any(row[i+1:])
   continue
  rank+=1
  for j in range(i+1,16):
   for k in range(i+1,16): A[j][k]-=row[j]*row[k]/pivot
 assert rank==len(supports[key])-1,(key,rank,supports[key])
 print(key,'exact strict reference rank',rank)
print('models',len(models))
