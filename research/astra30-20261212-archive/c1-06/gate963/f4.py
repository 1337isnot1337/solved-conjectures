from itertools import combinations
def ds(a):
 s=1
 for x in a:
    if s&(s<<x):return False
    s|=s<<x
 return True
def exists(A):return next((b for b in combinations(A,5)if ds(b)),None)
for n in (7,8):
 for h in range(n,18):
    t=next((a for a in combinations(range(1,2*h,2),n)if not exists(a)),None)
    if t:print(t,flush=True);break
 print(n,h,exists(range(1,2*n,2)),flush=True)
