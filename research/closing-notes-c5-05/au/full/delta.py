from trial import *
def f(X,r):
 Y=X**(.5/r)
 S=Y@Y.swapaxes(1,2)
 a=np.maximum(np.linalg.eigvalsh(S),0)
 return (a**r).sum(axis=1)-((Y**2).sum(axis=1)**r).sum(axis=1)
rng=np.random.default_rng(23)
for r in (1.02,1.1,1.35,1.75,2.,2.5,4.):
 X=np.exp(rng.uniform(-6,6,(6500,2,2)))
 A=rng.uniform(-1,1,X.shape)*X
 e=.001
 z=(f(X+e*A,r)+f(X-e*A,r)-2*f(X,r))/(e*e)
 print(r,(z>1e-5).sum(),np.max(z),X[z.argmax()].round(4).ravel(),flush=True)
