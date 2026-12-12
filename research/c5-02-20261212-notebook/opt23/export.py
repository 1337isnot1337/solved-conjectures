import sys, pickle, json, math
import numpy as np
from fractions import Fraction as F
TAG=sys.argv[1]
name=sys.argv[2]
dec=int(sys.argv[3])
L=10**dec
meta='source' if TAG=='rec' else TAG
labels,blocks,n,hz=pickle.load(open(meta+'-mat','rb'))
S=np.load(TAG+'-cert.npz')
g=-S['g']
d=S['d']
scale=L/min(d)
print('scale',scale,'check',min(d),max(d))
out={'second':0,'fourth':[],'cuts':[],'squares':[]}
for i,coef in enumerate(g[:n]):
 if coef<1.e-22:continue
 t,*args=labels[i]
 weight=scale*coef/hz[i]
 if t=='nonneg':continue
 if t=='second':
  assert args==[2]
  out['second']=round(weight)
 elif t=='fourth':
  v,s=args
  out['fourth'].append([v,s,round(weight)])
 elif t=='cut':
  r,key,u,U=args
  assert r==4
  # coalesce equal up to simultaneous relabelling later
  out['cuts'].append([key,u[U==1].tolist(),u[U==0].tolist(),round(weight)])
 else:raise ValueError(t)
k=n
for m,blks in blocks.items():
 for desc,u,f in blks:
  coeff=g[k:k+m*m].reshape(m,m);k+=m*m
  if np.abs(coeff).max()<1.e-19:continue
  t,r,key,*args=desc
  if t=='core':lab='1'
  if t=='degree':
   assert r==1
   lab='max' if args[1] else 'min'
  if t=='extra':
   lab=['max','min','class'][args[0]]
  if t=='class':
   assert args[0]==0 and r==1
   lab='class'
  if t=='local':
   q=args[0]
   if TAG=='rec' or TAG.startswith('eh'):
    assert q!=1
    lab='density' if q==0 else f'pair{q-2}'
   else:lab='density' if q==0 else f'pair{q-1}'
  e,V=np.linalg.eigh(coeff)
  assert e[0]>-1.e-18
  ks=e>1.e-21
  R=np.rint(np.sqrt(e[ks,None]*scale)*V[:,ks].T*np.asarray(f)[None,:]).astype(np.int64)
  if not np.any(R):continue
  out['squares'].append([lab,r,key,u.tolist(),R.tolist()])
assert k==len(g)
print('counts',len(out['cuts']),len(out['squares']),sum(len(x[-1]) for x in out['squares']))
print('moments',out['second'],out['fourth'])
print('ternary', sum(bool(r[2]) for r in out['cuts']))
with open(name,'w') as f:
 for key in ['cuts','squares']:out[key].sort()
 json.dump(out,f,separators=(',',':'))
 f.write('\n')

