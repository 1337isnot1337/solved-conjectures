from rhop import *
from uscalar import acheck
aa=np.loadtxt('p-gscan')
for x in aa[:9]:acheck(x,500,profile=True)
