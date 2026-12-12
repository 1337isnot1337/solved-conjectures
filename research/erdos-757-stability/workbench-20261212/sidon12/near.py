from low import *
if __name__=="__main__":
 C=Counter()
 for n,m,t,H in cases11():
  d=de(H)
  if p11(n,m,t) or n!=17:continue
  types=Counter()
  for x in d:
   if d[x]!=3:continue
   Y=dif(H,x)
   types[(len(list(co(Y))),min(de(Y).values()))]+=1
  print(n,m,t,sorted(d.values()),types,len(cover(H)))
  if max(d.values())==3:print(' '.join('.'.join(map(str,sorted(e))) for e in H))
