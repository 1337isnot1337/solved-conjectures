from wprobe import *
from pot import de
for n,m,t,H in cases11():
 if n!=17 or max(de(H).values())>3 or 8*n+7*m+4-33*t:continue
 v=[x for x,j in de(H).items() if j==3]
 M=sorted((tuple(sorted(v.index(x) for x in e if x in v)) for e in H),key=lambda s:-len(s))
 print(M, ' '.join(''.join(str(v.index(x)) if x in v else '_' for x in e)for e in H))
