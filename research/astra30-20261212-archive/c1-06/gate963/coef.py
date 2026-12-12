def gen(z):
 a=[];l=[]
 for i,s in enumerate(z):
    if i==0:t=s
    else:t=2*l[-1]-a[(i-1)//2]+s
    a.append(s+(l[-1] if i else 0)); l.append(t)
 return a,l
x,y=gen([0]+[1]*29)
print('u',y[:18]);print('x',x[:16])
print([(j,round(y[j]/(2**j-1),6),round((2**j-1)/y[j],6)) for j in range(1,25)])
for i in range(1,10):
 a,b=gen([int(j==i) for j in range(16)])
 print(i,b[i:i+8],round(b[-1]/2**(15-i),5))
