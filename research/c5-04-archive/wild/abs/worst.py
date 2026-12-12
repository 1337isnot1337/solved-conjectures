from rev import *
C=Count(43,630,3)
types=rtensor(43,3)[2]
for key,V in [('all',C.pair())]+[((0,j,r,l),C.bound(j,r,l))for j in range(2,4)for r in range(2,4)for l in range(1,min(j,r)+1)]+[((1,j,r,l),C.bound(j,r,l,1))for j in range(2,4)for r in range(j,4)for l in range(j)]:
 print(key,'max',round(C.mx(V),5),[(round(float(max(V[thing])),5),types[np.argmax(V*thing)])for thing in (C.sq,~C.sq)],'generic',round(float(V[-1]),6))
