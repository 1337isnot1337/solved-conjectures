from svopt import change
import json
from offdiagonal import *
from pathlib import Path
import verify_39
from tempfile import TemporaryDirectory
from receipt import evaluate
from nine import lower_bounds
from diagonal import diagonal
from pairs import cycle_prices
import gzip
import os

def case(infile,prices):
 out=[]
 with open(infile)as f:
  for line in f:
   r,*q,z=map(int,line.split());p=tuple(q)
   n=int(next(f));rows=[]
   for _ in range(n):
    k,a,b,d,e,h=map(int,next(f).split())
    t,c=change(p,k);assert t==k
    rows.append((k,a,b,c,(-d)//2))
   assert sum(v[3]for v in rows)==9139
   score=upper(p,z,rows,prices[",".join(map(str,p))][1])
   out.append((score,p))
 from cut_transfer import rooted
 assert sorted(p for v,p in out)==sorted(rooted(20))
 return max(out)
t=Path('../../')
best,p=case(t/'all.d',json.loads((t/'approx.json').read_text()))
print('alternate maximum',p,float(best),flush=True)
with gzip.open('inequalities.json.gz')as f:
 residual,c,r,fixed=evaluate(json.load(f),lower_bounds(t/'exact/covers'))
count,groups=cycle_prices(fixed,39)
lo=(-groups[False][0],-c,groups[False][0]-groups[True][0]-r)
a,c,r=diagonal(list(json.loads((t/'exact/diag.json').read_text())))
verify_39.compare(lo,(a+best,c+DELTA,r+ROOT+RHO))

