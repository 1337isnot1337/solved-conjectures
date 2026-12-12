from stripq import pair
import numpy as np
from math import comb
def score(l,r,x,pr=False):
 a,b,c,d,k=x
 S=np.arange(1001)/1000
 Y=a*S/((a-b)*S+2/r)
 C=sum(comb(l,i)*Y**(i//2) for i in range(0,l+1,2))
 E=sum(comb(l,i)*Y**(i//2) for i in range(1,l+1,2))
 cost=8*C/(r*r*a*E)
 h=c+d*S/(1+k*S)
 return (cost/h).max()
sets=[
 (5,5.9,[.16,.234,.295,1.20,.415]),
 (6,6.2,[.128,.203,.275,1.398,.534]),
 (7,7,[.105,.17,.234,1.49,.66]),
 (8,8,[.088,.14,.198,1.51,.755]),
 (9,9,[.074,.119,.18,1.53,.88]),
 (10,10,[.063,.101,.17,1.55,1.]),
 (11,11,[.055,.09,.16,1.55,1.]),
 (12,12,[.048,.08,.16,1.55,1.]),
 (13,13,[.042,.07,.16,1.55,1.]),
 (14,14,[.037,.062,.16,1.55,1.]),
 (15,15,[.033,.056,.16,1.55,1.])]
if __name__=='__main__':
 for l,r,x in sets:
  pp=[pair(l,x,j)for j in (0,2,4,8,16,32)]
  print(l,r,x,round(score(l,r,x),5),'edge',np.round(pp[0][:2],6),'seam',np.round([min(y[2:])for y in pp],6),flush=True)
