a=[list(map(int,x.split()))for x in open('arc.dat')]
for i in range(3,11):
 l=[v for v in a if v[0]==i]
 ok=[v for v in l if v[6]==0]
 print(i,len(l),len(ok), max(v[1] for v in l), min(v[4]for v in l), min(v[5]for v in l),min(v[6]for v in l))
 if ok:print(max(ok,key=lambda v:v[1]))
 else:print(min(l,key=lambda v:v[4]+2*v[5]+v[6]))
