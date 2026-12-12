from eql import *
f=sys.argv[1];m=np.zeros(len(X),bool);m[np.load(f+'.z.npy')]=True
save(m,f)
