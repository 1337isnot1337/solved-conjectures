from csv import DictReader
from math import isqrt
from pathlib import Path

path = Path(__file__).with_name("ancestry-8192.csv")
rows = [{k: int(v) for k,v in row.items()} for row in DictReader(path.open())]
assert len(rows) == 8192

def tau(n):
    return 2*sum(n % d == 0 for d in range(1, isqrt(n)+1)) - (isqrt(n)**2 == n)

for row in rows[:40]:
    s=row["root"]; square=s*s
    ancestors=[]
    for n in range(1, square+1):
        u=n; it=0
        while u<square:
            u+=tau(u);it+=1
        if u==square:
            ancestors.append((n,it))
    assert (row["earliest"],row["ancestors"],row["depth"],row["parents"]) == (
        ancestors[0][0], len(ancestors), max(it for _,it in ancestors),
        sum(it==1 for _,it in ancestors))
print("Directly checked all four columns for roots 1 through 40")
for start in (256,512,1024,2048,4096):
    block=rows[start:2*start]
    for parity in (0,1):
        subset=[r for r in block if r["root"]%2==parity]
        print(start,parity,len(subset),*[sum(f(r) for r in subset) for f in
              (lambda r:r["parents"]>0,
               lambda r:r["earliest"]<(r["root"]-1)**2,
               lambda r:r["earliest"]<(r["root"]-10)**2,
               lambda r:r["earliest"]==1)])
