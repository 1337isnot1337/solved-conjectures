from richproj import *
Z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10)
def show(tag):
 g=np.load(tag+'g.npy');x=np.load(tag+'x.npy')
 print('score',tag,np.percentile(g[W==0],[0,.1,1,5,25,50,90,99,100]),g[1663],g[5162])
 for i in np.argsort(-x)[:10]:print(i,''.join(map(str,Z[i])),round(g[i],6),round(x[i]/x.sum(),6))
 print('types',[(j,round(float(H.sum()/x.sum()),3))for j,H in enumerate(blocks(M@x))])
if __name__=='__main__':show('fast')
