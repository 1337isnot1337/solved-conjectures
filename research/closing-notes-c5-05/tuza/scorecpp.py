import itertools as it,json
d=json.load(open("signed-weights.json"))
F=set("012 013 014 023 025 045 124 125 135 234".split())
R=[]
for p in it.permutations("012"):
 R.append(str.maketrans("012345","".join(p)+"".join(str(int(b)+3)for b in p)))
def values(h,w):
 return [w[(n:=min(q.translate(a)for a in R))]if n in w else 0 for q in []]
def table(t,r):
 return next((r[q] for q in {t.translate(a) for a in R} if q in r),0)
def triple(t,r):
 return next((r[''.join(sorted(t.translate(a)))]for a in R if ''.join(sorted(t.translate(a)))in r),0)
for t,W in d["balanced"].items():
 q=[table("".join(x),W)for x in it.product("012345",repeat=len(t))]
 assert all(sum(q[i:i+6])==0 for i in range(0,len(q),6))
 print(t,*q)
for t,sgn in [('013',1),('358',-1)]:print(t,*[sgn*triple("".join(x),d['triangles']) for x in it.product("012345",repeat=3)])
