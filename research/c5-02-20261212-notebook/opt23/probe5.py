import numpy as np, scipy.sparse as sp, pickle
def report(tag):
 a=np.load(tag+'-cert.npz')
 x,d,g=(a[k] for k in ('x','d','g'))
 print('d',min(d),max(d),'gx',g@g)
 L,K,n=pickle.load(open(tag+'-mat','rb'))
 print('rows',len(L),'n',n,'blocks',len(K),sum(map(len,K.values())))
 k=0;nn=0
 for i,l in enumerate(L):
  r=k+np.count_nonzero(np.asarray(l.multiply(l).sum(1)).ravel()>1.e-24)
  q=np.nonzero(g[k:r]<0)[0]
  nn+=len(q)
  if len(q):print('line',i,'starts',k,'shape',l.shape,'size',len(q),'nz',q[:10],'g',np.round(-g[k+q].sum()*1.e9,4))
  k=r
 print('total nnz',nn)
 assert k==n
 for m,ll in K.items():
  t=[]
  for l in ll:
   r=k+m*m
   eig=np.linalg.eigvalsh(-g[k:r].reshape(m,m))
   t.append(sum(eig>1.e-16))
   k=r
  print('order',m, 'ranks',t)
 assert k==len(g)
report('p5')
