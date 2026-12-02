from fractions import Fraction as F
import json
from pathlib import Path

import numpy as np

home=Path(__file__).resolve().parent
z=np.load(home/'rooted-grid-solution.npz')
system=[[F(int(x)) for x in row] for row in np.column_stack((z['matrix'],z['rhs']))]
weights=z['weights']
pivots=[]
active=0
for col in range(len(weights)):
    r=next((r for r in range(active,len(system)) if system[r][col]),None)
    if r is None: continue
    system[active],system[r]=system[r],system[active]
    pivot=system[active][col]
    system[active]=[v/pivot for v in system[active]]
    for j,row in enumerate(system):
        if j!=active and row[col]:
            system[j]=[x-row[col]*y for x,y in zip(row,system[active])]
    pivots.append(col)
    active+=1
assert all(not row[-1] for row in system[active:])
mass=[F(round(x*10**12),10**12) for x in weights]
for i,p in enumerate(pivots):
    mass[p]=system[i][-1]-sum(system[i][j]*y for j,y in enumerate(mass) if j!=p)
assert min(mass)>=0
assert all(sum(int(a)*m for a,m in zip(row,mass))==int(b) for row,b in zip(z['matrix'],z['rhs']))
density=-sum(int(a)*m for a,m in zip(z['obj'],mass))/12
assert density>F(1,2)
labels=z['labels']
vertices=z['vectors']
cubes=[]
rooted=[[],[],[]]
for j,m in zip(z['support'],mass):
    if not m: continue
    if j<len(labels):
        cubes.append([''.join(str(int(x)) for x in labels[j]),str(m)])
    else:
        a,i=divmod(int(j)-len(labels),len(vertices))
        rooted[a].append([list(map(int,vertices[i])),str(m)])
out={'denominator':int(z['denom']),'density':str(density),'cubes':cubes,'rooted':rooted}
(home/'rooted-grid-rational.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['density'],float(density),'cubes',len(cubes),'rooted',list(map(len,rooted)))
