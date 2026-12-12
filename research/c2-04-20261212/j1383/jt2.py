from jtable import *
from numer import optimize
D=Counter()
for i,j,l,w in cases():
 if i not in J or j not in J:continue
 r=int(3*term(i,j))-3*len(l)
 if r>=2:continue
 val,v=optimize(3,w,b=9,steps=350)
 D[r,round(val,8)]+=1
print(D)
