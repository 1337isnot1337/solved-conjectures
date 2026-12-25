from template import *
def outside(a,x,V):
 return [(i,bits(a[i]),triangle(a,i)) for i in bits(a[x]) if i not in V]
def bicliques(a,d):
 A={x for x in d if d[x]>=3}
 for r in itertools.combinations(A,3):
  t=set.intersection(*(set(bits(a[i]))for i in r)) & A
  for c in itertools.combinations(t,3):
   if min(r)<min(c):yield r,c
if __name__=='__main__':
 seen=set()
 for w,a,r,d in sorted(calc(),key=lambda t:-t[0]):
  if w<2.04999:break
  b=[(u,v)for u,v in bicliques(a,d) if all((x,y)in r or(y,x)in r for x in u for y in v)]
  def profile(u,v):
   return ([d[i]for i in u],[d[i]for i in v])
  print(round(w,6),len(b),profile(*b[0])if b else '-')
  if w>2.07 or w<2.056:
   if b:
    u,v=b[0]
    for i in u+v:print(i,' '.join(str(j)+('t' if triangle(a,j) else 'o')+str(a[j].bit_count())for j in bits(a[i])if j not in u+v),end='; ')
    print()
