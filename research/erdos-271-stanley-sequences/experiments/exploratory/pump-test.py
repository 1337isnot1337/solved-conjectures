from pump import Labels
from itertools import combinations
import sys,time
m,bound=map(int,sys.argv[1:]); tab=Labels(m); st=time.monotonic()
data=set()
for i in range(1,bound+1):
    if i%40==0: print(i,len(data),time.monotonic()-st,flush=True)
    start=tab.prefix(i)
    for d in range(4):
        data.update(tab.cycle(start,(d,)))
print('done',len(data))
