from fan import *
def getcost(z):
 x=np.array(E);d=np.zeros((5,5),int)
 for (a,b),v in zip(V,z):d[a,b]=d[b,a]=v
 d[0,1]=d[1,0]=100
 aa=d[x[:,0,None],x[:,0]]+d[x[:,1,None],x[:,1]]; bb=d[x[:,0,None],x[:,1]]+d[x[:,1,None],x[:,0]]
 return np.minimum(aa,bb)
def test(z,w):
 f=getcost(z)
 l=np.repeat(range(9),w); t=l[linear_sum_assignment(-f[l[:,None],l])[1]]
 val=f[l,t].sum()-2*np.dot(w,z[1:])
 return val,list(zip(l,t))
if __name__=='__main__':
 rays=np.loadtxt('rays.txt',int)
 for w in ([2]*6+[1]*3,[1]*9,[1]*6+[2]*3):
  res=[(test(z,w),tuple(z)) for z in rays];bad=[z for (a,_),z in res if a>0]
  print('test',w,len(res),len(bad),sum(a==0 for (a,_),z in res),max(res));print(bad[:2])
