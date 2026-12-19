import sys
d=[]
for line in open(sys.argv[1]):
 p=line.split()
 if len(p)<8:continue
 u,v=map(int,p[:2]);d.append((u,v,7*v-18*u))
print('ends',d[-1])
for start in [1,128,512,1024]+list(range(2048,d[-1][0],1024)):
 r=[e for u,v,e in d if start<=u<start+1024];print(start,min(r),max(r),round(sum(r)/len(r),2))
