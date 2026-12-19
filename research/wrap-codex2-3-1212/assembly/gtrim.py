from pathlib import Path
import subprocess as sp
p=Path('HISTORY.md')
t=p.read_text()
a=t.index('## 12 December 2026 — Spectral and rooted bounds for Möbius ladders')
b=t.index('\n## ',a+2)+1
assert t[a:b].count('green-12-abelian-mobius-ladder/')==3
r=t[:a]+'## 12 December 2026 — Green’s Problem 12\n\n[Two partial bounds](results/green-12-abelian-mobius-ladder/) cover small Fourier coefficients and small difference sets.\n\n'+t[b:]
assert len(r.encode())<400000,len(r.encode())
p.write_text(r)
print('HISTORY bytes',len(r.encode()))
