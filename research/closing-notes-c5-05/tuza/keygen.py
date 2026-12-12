from prog import *
def calc(n):
 V=[];I=[];J=[];D=[];A={}
 def put(key,m):
  if m:
   I.append(A.setdefault(key,len(A)));J.append(len(V));D.append(m)
 for Y in product(range(6),repeat=n):
  if red(Y)!=Y or not Yvalid(Y):continue
  for U in words(Y):
   h=Y+U
   if U>U[::-1] or h!=red(h) or h>red(Y+U[::-1]):continue
   t=Counter()
   for w in [U,U[::-1]]:
    for j,x in enumerate(w):
     if j>0 and not '--short' in sys.argv:break
     key=Y+(j,)
     t[0,key,red(Y+(x,))]+=6
     for y in range(6):t[0,key,red(Y+(y,))]-=1
    # shift
    if '--short' not in sys.argv:
     t[1,red(Y+w[:-1])]+=1;t[1,red(Y+w[1:])]-=1
    # each pair U0,Uk independent; triangles identically distributed sym
    base=(Y[0],w[0],w[1])
    for k in range(n):
     if '--short' in sys.argv or '--fullpairs' in sys.argv: it=range(n-k)
     else:it=[0]
     for j in it:
      a=Y[k];b,c=w[j],w[j+k+1]
      t[2,k,j,red((a,b,c))]+=1;t[2,k,j,red(base)]-=1
    a,b,c=base
    for g in [(b,c,a),(c,a,b),(a,c,b)]:
     t[3,red(g)]+=1;t[3,red(base)]-=1
    # triangle joint marginals, compare prescribed x,y pair
    t[4,red((a,b))]+=1;t[4,red((b,c))]-=1
    t[5,]+=1-2*(a<3)
    for s in range(2,n+1):
     m=n//s
     t[6,s,red(Y[:m]+w[:m+1])]+=1;t[6,s,red(Y[s-1::s]+w[::s])]-=1
   for key,m in t.items():put(key,m)
   V.append(h)
 Path("pkeys"+str(n)+".pickle").write_bytes(pickle.dumps(list(A)))
 B=sp.csr_matrix((D,(I,J)),shape=(len(A),len(V)),dtype=float)
 stamp('shape',B.shape,B.nnz)
 np.save('pr'+str(n)+'.npy',np.array(V))
 sp.save_npz('pr'+str(n)+'.npz',B)
 if '--skip' in sys.argv:return
 eq=sp.vstack([B,sp.csr_matrix(np.ones((1,len(V))))])
 b=np.zeros(eq.shape[0]);b[-1]=1
 r=opt.linprog(np.zeros(len(V)),A_eq=eq,b_eq=b,method='highs-ipm',options={'presolve':True,'disp':True,'time_limit':900,'run_crossover':'off'})
 stamp('result',r.message)
 if r.x is not None:np.save('psol'+str(n)+'.npy',r.x);stamp('support',sum(r.x>1.e-8))
if __name__=='__main__':calc(int(sys.argv[1]))
