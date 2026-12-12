from fsmall import *
q=Setup()
def potentials(y):
 out={};i=0
 for k in range(6):
  i+=1
  links={}
  for x in q.nodes[k]:
   for w,j,v in letters(k,x):links[w]=0
   i+=1
   d=[0]*8
   for b in range(5):
    if x[b]:
     assert b<3
     d[b]=int(y[i]);i+=1
   for b,(r,t)in enumerate(ab):
    if x[b]*(k-r-2*t):
     assert t<3-r
     d[3+3*r+t]=int(y[i]);i+=1
   if any(d):out['+',x]=d
  for w in links:
   i+=1
   d=[0]*8
   for b in range(5):
    if w[b+5]:
     assert b<3
     d[b]=int(y[i]);i+=1
   for b,(r,t)in enumerate(ab):
    if t*w[b]:
     assert t<=3-r
     d[3+3*r+t-1]=int(y[i]);i+=1
   if any(d):out['-',w]=d
 assert i==len(y)
 return out
if __name__=='__main__':
 y=np.load(sys.argv[1])
 w=int(sys.argv[2])
 a=potentials(np.rint(y*w))
 with open(sys.argv[3],'w')as o:
  for (s,x),d in sorted(a.items(),key=lambda it:(sum(it[0][1][5:]),it[0])):
   assert not x[4]+x[8]+x[9]
   print(s,*x[:4],*x[5:8],*d,file=o)
 print(len(a),sum(np.count_nonzero(v)for v in a.values()))

