import sys
data=[list(map(int,row.split()[:4]+row.split()[5:])) for row in open(sys.argv[1])]
M=data[-1][0]
print("max violations",[(u,v,f)for u,v,x,y,a,b,f in data if v!=f][:8])
for c in range(2):
 d=[a for a in data if a[0]%2==c]
 bad=[(u,v,s,t) for (u,v,*o),(s,t,*p)in zip(d,d[1:])if v>t]
 print(c,"desc",len(bad),bad[:5],bad[-5:])
for i in range(5):
 start=M//2**(i+1); stop=M//2**i;g=[(y/x,u,v,a)for u,v,x,y,a,b,f in data if start<u<=stop]; print(start+1,len(g),min(g),max(g),sum(r for r,*_ in g)/len(g))
print(data[-4:])
