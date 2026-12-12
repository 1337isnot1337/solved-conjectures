from pathlib import Path
s=Path('opt.py').read_text().replace('if extra==2:cap0=[20,53,0,0,40,43][p]','if extra==2:cap0=[15,45,0,0,36,40][p]').replace("for i in range(N):\n  if len",'''seen=set()
 for i,y0 in enumerate(P):
  if len(y0)<4:continue
  for mask in range(1<<4):
   emp=15^mask
   row=Counter()
   submask=emp
   while True:
    row[sub[i][submask|mask]]-=(-1)**submask.bit_count()
    if submask==0:break
    submask=(submask-1)&emp
   sk=frozenset(row.items())
   if sk not in seen:seen.add(sk);ie.append((row,0))
 for i in range(N):
  if len''')
Path('o2.py').write_text(s)
