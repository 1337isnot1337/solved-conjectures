import ast
from pathlib import Path
import flong as lc
def tab(q):
 return [(a,b) for v,a,b in (map(int,l.split())for l in Path(f's37_7_666/root-{q}.txt').read_text().splitlines())]
tables={q:tab(q)for q in range(7,38,3)}
root,tabs={},{}
for line in Path('price7b.log').read_text().splitlines():
 if line.startswith('#'):continue
 k,w,h=ast.literal_eval(line)
 if k not in (620,601,585,565,540,510,450,380):continue
 lc.INEQ,lc.EQ=w[:8],w[8:]
 lc.MOMENTS=h
 bounds=lc.long_bounds(tables)
 print(k,bounds[k],flush=True)
 tabs[k]=bounds
for m in range(222,667):root[m]={k:v[m]for k,v in tabs.items()}
Path('prcs2.dat').write_text(repr(root))

