from pc0 import *
def code(a,r,d):
 # graph invariant only used for prototype speed
 color=[d[i] for i in range(len(a))]
 for _ in range(6):
  color=[hash((color[i],tuple(sorted((color[j],r.get((i,j),r.get((j,i),-1)))for j in bits(a[i]))))) for i in range(len(a))]
 return tuple(sorted(color))
def write(f,a,r,d):
 print(len(a),len(r),*a,*[i for x,y in r for i in (x,y)],file=f)
with open('rootsq','w')as f,open('fullq','w')as ff:
 seen=set()
 for w,a,r,d in sorted(readfile(),key=lambda t:-t[0]):
  write(ff,a,r,d)
  s=code(a,r,d)
  if s in seen:continue
  seen.add(s)
  write(f,a,r,d)
 print(len(seen))
