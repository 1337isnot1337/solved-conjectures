from an import *
from itertools import combinations_with_replacement as cwr
@cache
def rooted_trees(n):
 if n==1:return ((),)
 choices=[t for d in range(1,n) for t in rooted_trees(d)]
 def walk(total,start):
  if total==0:yield ();return
  for i in range(start,len(choices)):
   a=choices[i]
   if sz(a)>total:break
   for r in walk(total-sz(a),i): yield (a,)+r
 return tuple(walk(n-1,0))
def test(n):
 seen={}
 for k in range(2,n+1):
  groups=defaultdict(list)
  for t in rooted_trees(k):groups[u(t)].append(t)
  for group in groups.values():
   for x,y in combinations(group,2):
    for a,b in [(x,y),(y,x)]:
     key=(tuple((Counter(a)-Counter(b)).elements()),tuple((Counter(b)-Counter(a)).elements()))
     if key in seen:
      p1,p2=seen[key]
      print('bad',sz(a),sz(p1),name(a),name(b),name(p1),name(p2),flush=True)
      return
     seen[key]=a,b
  print(k,len(groups),len(seen),flush=True)
test(int(sys.argv[1]))
