from profiles import *
for w,a,red,d in sorted(readfile(),key=lambda t:-t[0]):
 if w not in {2.077609,2.026756,2.056838,2.016425,2.072823} or w in globals().setdefault('done',set()):continue
 done.add(w)
 print(w)
 for x in range(len(a)):
  if d[x]<1 and len(bits(a[x]))<=1:continue
  print(str(x)+'('+str(d[x])+')',' '.join(str(y)+('/'+str(red.get((x,y),red.get((y,x)))) if (x,y) in red or (y,x) in red else '') for y in bits(a[x])))
