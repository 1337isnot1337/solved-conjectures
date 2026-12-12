exec(open('screen.py').read().split('for p,n in [(')[0])
add={}
for line in open('sd.log'):
 n,d,r=map(int,line.split()[:3]);m=2**n-1
 if n not in add:add[n]=table(2,n)[0]
 a=add[n]
 v=2+sum(1 for i in range(1,m) if a[i*d%m]==a[i]*d%m)
 if v!=2:print(n,d,r,v)
