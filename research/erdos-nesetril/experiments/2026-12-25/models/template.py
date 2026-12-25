from core import *
from triple import triangle, triple
def show(a,r,d):
 for x in range(len(a)):
  if d[x]<1 and len(bits(a[x]))<=1:continue
  print(str(x)+'('+str(d[x])+')',' '.join(str(y)+('/'+str(r.get((x,y),r.get((y,x)))) if (x,y) in r or (y,x) in r else '') for y in bits(a[x])))
def calc():
 done=set()
 for w,a,r,d in readfile():
  s,l=core(a,r)
  if s<=2 or (tuple(l),tuple(sorted(d.values())))in done:continue
  done.add((tuple(l),tuple(sorted(d.values()))))
  yield float(s),a,r,d
if __name__=='__main__':
 for w,a,r,d in sorted(calc(),key=lambda t:-t[0])[:4]:
  print(w)
  show(a,r,d)
