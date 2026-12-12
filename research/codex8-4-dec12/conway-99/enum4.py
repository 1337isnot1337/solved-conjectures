from itertools import combinations_with_replacement
for s in combinations_with_replacement(range(36,61,4),3):
 m=[sum(s)//4-x//2 for x in s];l=36-sum(m)
 if l<0 or min(m)<8:continue
 for R in range(2*min(m)+1):
  e=[2*x-R for x in m];h=7*l-sum(e)
  if h%2 or not 0<=h<=l*l//2 or any((3*x+y)%2 or 3*x+3*y+max(0,y-x)>x*(x-1)-3*x-y for x,y in zip(m,e)):continue
  if any(y>x*l for x,y in zip(m,e)):continue
  for x,y in zip(m,e):
   S=2*x*x-9*y-8*(sum(m)-x)+6*(sum(e)-y)
   if S<2*(3*x+y) or (S-2*(3*x+y))*l<y*y:break
  else:print('survives',s,m,l,e,h)
