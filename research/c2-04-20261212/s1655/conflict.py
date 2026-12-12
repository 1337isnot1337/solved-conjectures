from cyclecover import *
L=list(reduce_fan())[25]; C=list(cycles(L,3))
p=lpsetC(L,C);bad,_,_=inspect(L,p)
lpsetC(L,C+bad,True)
print([(i,rays.index(canon(z)),''.join(map(str,z))) for i,z in enumerate(L)])
g=cals(L)[1]
print([(t,g[:,steps(t)].tolist()) for t in bad[:1]])
for k in range(10):
 M=[z for i,z in enumerate(L) if i!=k]
 print(k,lpsetC(M,C+bad).success)
