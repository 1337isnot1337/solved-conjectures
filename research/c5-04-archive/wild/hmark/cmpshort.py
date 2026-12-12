from diagDef import dupper as long
from diagshort import dupper as short
for rho in [0,.15,.3,.4]:
 print(rho,short(rho*2/3,rho),long(rho*2/3,rho),flush=True)
