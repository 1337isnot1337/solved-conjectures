from template import *
from preselect import cert
def prop(a,r,d):
 q=[(x,y) for x,y in r if d[x]==d[y]==5]
 return len(q),sum(cert(a,x,y) for x,y in q)
seen={}
for w,a,r,d in readfile():
 k=(len(r),*prop(a,r,d))
 seen[k]=max(w,seen.get(k,0))
for k,w in sorted(seen.items(),key=lambda t:-t[1]):print(w,k)
