from prog import *
K=pickle.load(open('pkeys4.pickle','rb'));M=sp.load_npz('full4.npz')
keys={}; I=[];J=[]; A=[]
mode=int(sys.argv[1])
def add(h,m=1):
 I.append(keys.setdefault(h,len(keys)));J.append(i);A.append(m)
for i,k in enumerate(K):
 if k[0]!=1:
  if k[0]==0 and mode<0:
   g=k[2]
   for j in range(4):add(('f',j,red((g[j],g[-1]))))
  else:add(k)
  continue
 h=k[1]
 for j in range(3):add(('u',j,h[:4]+h[4+j:5+j]))
 if mode==0:continue
 for j in range(3):
  for l in range(j+1,4):
   add(('t',j,l,red((h[l-j-1],h[j+4],h[l+4]))))
 if abs(mode)==1:continue
 for j in range(2):add(('a',j,red(h[:2]+h[j+4:j+7])))
 if abs(mode)==2:continue
 for j in range(1):add(('b',j,red(h[:3]+h[j+4:j+8])))
D=sp.csr_matrix((A,(I,J)),shape=(len(keys),len(K)))
P=D@M;P.eliminate_zeros();stamp('coarse',mode,P.shape,P.nnz)
sp.save_npz('coarse'+str(mode)+'.npz',P)
sp.save_npz('proj'+str(mode)+'.npz',D)
Path('ck'+str(mode)+'.pkl').write_bytes(pickle.dumps(list(keys)))
