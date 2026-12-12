from markedmom import *
import json,sys
from collections import Counter,defaultdict
from scipy import linalg as la
def unpickle(f):
 with open(f+'-raw','rb') as file:
  return pickle.load(file)
def extract(f,lp=False,S=10**9):
 args,H,B,labels,eq,blocks,z,g,hz,x=unpickle(f)
 assert N==5 and args.a==50 and args.low==0 and args.high==80
 D=H.shape[1]
 terms=[];weights=[];vecs=[]
 Y=-g[:H.shape[0]]/hz
 for i in np.nonzero(Y>1.e-23)[0]:
  if labels[i][1]=='trivial':continue
  terms.append(labels[i]);weights.append(Y[i]);vecs.append(H.getrow(i).toarray()[0])
 q=H.shape[0]
 for n,b in blocks:
  for tag,u,scale,a in b:
   m=-g[q:q+n*n].reshape(n,n)
   q+=n*n
   e,U=np.linalg.eigh(m)
   for i in np.nonzero(e>max(1.e-23,e[-1]*1.e-9))[0]:
    h=U[:,i]*scale
    norm=np.linalg.norm(h)
    h/=norm
    weights.append(e[i]*norm**2)
    terms.append(('gram',tag,u,h))
    vecs.append(np.outer(h,h).ravel()@a)
 A=np.array(vecs)
 weights=np.array(weights)
 obj=A.T@weights
 full=obj-np.minimum(g[:D],0.)
 P=np.vstack([np.ones(D),B.toarray()]).T
 target=la.lstsq(P,full)[0]
 free=-target[1:]
 t=obj+free@B
 print('before:',t.min(),t.max(),'full',target[0], 'num',len(terms),len(free), Counter(a[1] if a[0]!='gram' else a[1][1] for a in terms))
 if lp:
  from scipy.optimize import linprog
  C=np.vstack([A,B.toarray(),-B.toarray()])
  size=np.maximum(abs(C).max(1),1.e-15)
  M=C/size[:,None]
  lp0=linprog(np.ones(len(M)),A_ub=M.T,b_ub=-np.ones(D),bounds=(0,None),method='highs',options={'threads':1})
  note('sparsity',lp0.message)
  if lp0.success:
   yy=lp0.x/size
   weights=yy[:len(A)];free=yy[len(A):len(A)+len(free)]-yy[-len(free):]
   t=A.T@weights+free@B
 assert t.max()<0,t.max()
 L=1./max(np.max(weights),np.max(abs(free)))
 print('margin',-t.max()*L,'maxcoeff',1./L)
 scalars=Counter();cuts=Counter();gram=defaultdict(list)
 for coeff,lab in zip(weights,terms):
  if coeff*L<1.e-17:continue
  if lab[0]=='gram':
   _,tag,u,h=lab
   V=tuple(int(round(q)) for q in S*np.sqrt(L*coeff)*h)
   if any(V):gram[tuple(map(str,tag)),tuple(map(int,u))].append(V)
  elif lab[1]=='cut':
   ep,_,r,key,u,y=lab
   plus=tuple(int(a) for a,v in zip(u,y) if v>0)
   zero=tuple(int(a) for a,v in zip(u,y) if v==0)
   cuts[int(ep),int(r),int(key),plus,zero]+=int(round(coeff*L*S*S))
  else:
   scalars[lab]+=int(round(coeff*L*S*S))
 for t,v in zip(eq,free):scalars[t]+=int(round(v*L*S*S))
 data=dict(percent=args.a)
 data['linear']=[[*k,v] for k,v in sorted(scalars.items()) if v]
 data['cuts']=[[*k,v] for k,v in sorted(cuts.items()) if v]
 data['squares']=[[[int(k[0][0]),k[0][1],*map(int,k[0][2:])],k[1],v] for k,v in sorted(gram.items())]
 print('terms',Counter(a[1] for a in data['linear']),'cuts',Counter(a[1] for a in data['cuts']),'squares',Counter(a[0][1] for a in data['squares']))
 out=f+('-sp' if lp else '')+'.json'
 with open(out,'w') as fi:
  fi.write('{\n  "percent": '+str(data['percent']))
  for k in ('linear','cuts','squares'):fi.write(',\n  "'+k+'": [\n    '+',\n    '.join(json.dumps(a) for a in data[k])+'\n  ]')
  fi.write('\n}\n')
if __name__=='__main__':extract(sys.argv[1],'--lp' in sys.argv)
