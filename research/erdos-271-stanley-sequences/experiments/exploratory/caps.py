from itertools import combinations
def candidates(b,m):
 for ds in combinations(range(b),m):
    if ds[0]!=0:continue
    D=set(ds)
    if any((2*x-y)%b in D for x in D for y in D if x!=y):continue
    if len({(2*x-y)%b for x in D for y in D})<b:continue
    yield ds
for b in range(3,22):
 for m in range(2,8):
    if m*m<=b:continue
    vals=list(candidates(b,m))
    if vals:
       mods=[D for D in vals if len({(2*x-y)%b for x in D for y in D if x>=y})==b]
       print(b,m,len(vals),len(mods),mods[:1] if mods else vals[:1],flush=True)
