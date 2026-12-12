from inter import *
a=counts(195);d=D(195)
b=[0]*55
for x in open('derrlog'):
 if x.startswith('@'):
  n,*c=x[1:].split();b[int(n)]=max(map(float,c[9:]))
for h in [8,9,10,11,12]:
 print('h',h,'early',sum(max(0,b[k]-h/k/(k-1)) for k in range(22,48)))
 for N in (45,47,48,49,50,51,52,53,54):
  i=[(n,max(0,I(n,d,a)[0][0]-h/n/(n-1))) for n in range(N+1,100)]
  print('N',N,'total',round(h/21+sum(max(0,b[k]-h/k/(k-1)) for k in range(22,48))+sum(e for n,e in i),4),end='; ')
 print()
 for n in [48,50,55,60,70,80,90,100,120,140,150,160,170,180,190]:
  q=1+max(i for i in range(n//2+1) if R(n,n-i,a)>h/n/(n-1))
  print(n,q,end='|')
 print()
