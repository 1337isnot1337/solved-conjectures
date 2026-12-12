exec(open("scalar.py").read().split("for s in [")[0].replace('t=g(2*a1)*(s+(1-s)*m1)/4','t=np.minimum(a1*a1,a1/2)*(s+(1-s)*m1)'))
for s in [.3,.25,.225,.205,.2,.18,c*c,.16,.12,.1]:
 M=cloud(s)
 v=np.minimum(M[:,0],M[:,1]); w=v.argmax()
 print('self',s,v[w],np.round(M[w],4),flush=True)
 cur=0
 rng=np.random.default_rng(82)
 for i in rng.choice(M[M[:,0]>1.e-8],300,replace=True):
  V=np.minimum(i[0]+M[:,0],i[2]+M[:,2]-2*np.maximum(i[3],M[:,3]))
  k=V.argmax()
  if V[k]>cur:cur=V[k];b=i,M[k]
 print('mix',s,cur,np.round(b,3) if cur>0 else '',flush=True)
