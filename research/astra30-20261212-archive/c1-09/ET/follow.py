from sdp5 import *
Z=np.fromfile('O5.dat',dtype='uint8').reshape(-1,10)
M=sp.load_npz('flags.npz')
def check(tag):
 g=np.load(tag+'g.npy')
 x=np.load(tag+'x.npy')
 print('g percentiles',np.percentile(g,[0,.1,1,2,5,10,50,100]))
 for i in np.argsort(-x)[:15]: print(i,''.join(map(str,Z[i])),round(g[i],6),round(x[i]/x.sum(),6))
 print('extreme',[(n,round(float(np.sum(H)/np.sum(x)),2))for n,H in enumerate(blocks(M@x))])
if __name__=='__main__':check('c5')
