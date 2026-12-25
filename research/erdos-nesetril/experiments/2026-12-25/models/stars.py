from preselect import *
def candidates(a,r,d):
 ret=[]
 for x,y in r:
  if d[x]!=5 or d[y]!=5 or not cert(a,x,y):continue
  def ntri(x):return sum(triangle(a,z) for z in bits(a[x]))
  def deg4(x):return sum((a[x]&s).bit_count()>=4 for s in a)-1
  ret.append(tuple(sorted([(ntri(x),deg4(x)),(ntri(y),deg4(y))])))
 return ret
if __name__=='__main__':
 seen=set()
 for w,a,r,d in sorted(readfile(),key=lambda t:-t[0]):
  if w<=2.05:break
  c=candidates(a,r,d)
  if tuple(sorted(set(c)))not in seen:
   seen.add(tuple(sorted(set(c))))
   print(w,len(c),sorted(set(c)))
