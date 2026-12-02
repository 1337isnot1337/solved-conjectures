import sys
from zipfile import ZipFile
from math import log, log1p
from collections import defaultdict
cuts=[100,1000,10000,100000,200000]
totals=defaultdict(float)
counts=defaultdict(int)
with ZipFile(sys.argv[1] if len(sys.argv) > 1 else 'tian.zip') as z:
    for row in z.read('data/data_ep200000/ep_sets.txt').decode().splitlines():
        l,r=row.split(':'); p=int(l); roots=[int(v) for v in r.split()]
        if not roots or roots[-1]!=p-1: raise ValueError(p)
        while cuts and p>cuts[0]:
            print(cuts.pop(0),dict((k,round(v,6)) for k,v in totals.items()),dict(counts))
        for i,d in enumerate(roots):
            label='terminal' if d==p-1 else 'first' if i==0 else 'other'
            totals[label]+=log1p(1/d)/log(p)
            counts[label]+=1
print(cuts[-1], dict((k,round(v,6)) for k,v in totals.items()),dict(counts))
