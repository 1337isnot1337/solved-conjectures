from certplan import *
for k,z in enumerate(rays):
 p=fixed(z)
 print(k,''.join(map(str,z)),12*sum(z[1:])-sum(p),12*sum(z[7:])-sum(p[6:]),','.join(map(str,p)))
