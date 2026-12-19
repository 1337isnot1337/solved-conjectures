from pathlib import Path
import subprocess as sp
from scripts.check_readme_verification import parse_results
def get(*args):return sp.check_output(['git',*args]).decode()
def read(r,p):return get('show',r+':'+p)
orig='6e923521342166c7f482fdf1b5c75de6004e7b71'
base=get('rev-parse','MERGE_HEAD').strip()
slug='green-12-abelian-mobius-ladder'
old='830dca49c'
tab={'README.md': [('- [Erdős’s minimum overlap problem]',1,'- [Shallit’s divisibility problem')],'CONTENTS.md':[('- **Erdős’s minimum overlap problem.**',1,'- **Shallit’s divisibility problem')],'HISTORY.md':[('## 11 December 2026 — Exact forbidden subset sums',4,'## 12 December 2026 — The exponent for dense iterated sumsets')],'docs/lean-status.md':[('| Erdős’s minimum overlap problem |',1,'| Sparse random Cayley graphs and forbidden sums |')],'docs/verification.md':[('## Erdős’s minimum overlap problem',6,None)],'.github/workflows/verify.yml':[('      - name: Check the minimum-overlap window',4,None)],'scripts/build_site.py':[('    "erdos-36-minimum-overlap":',1,'    "hutchinson-richter-seymour":'),('    "Erdős’s minimum overlap problem":',1,'    "Hutchinson–Richter–Seymour’s uniform width question":')]}
conflicts=get('diff','--name-only','--diff-filter=U').splitlines()
assert set(conflicts)<=set(tab),conflicts
assert not get('ls-tree','--name-only',base,'results/'+slug)
out={}
for p,keys in tab.items():
 lines=read(orig,p).splitlines(True); current=read(base,p).splitlines(True)
 assert slug not in ''.join(current)
 for oldanchor,n,newanchor in keys:
  ix,=[i for i,t in enumerate(lines) if t.startswith(oldanchor)]
  plus=lines[ix-n:ix];assert slug in ''.join(plus)
  j,=[i for i,t in enumerate(current) if t.startswith(newanchor or oldanchor)]
  current[j:j]=plus
  del lines[ix-n:ix]
 assert ''.join(lines)==read(old,p),p
 out[p]=''.join(current)
assert parse_results(out['README.md'])==parse_results(read(base,'README.md'))
print('Results preserved',len(parse_results(out['README.md'])),base)
for p,text in out.items():Path(p).write_text(text)
sp.run(['git','add',*out.keys()],check=True)
paths=get('diff','--name-only','--cached',base).splitlines()
assert set(paths)==set(get('diff','--name-only',old,orig).splitlines()),paths
assert not get('diff','--cached','--name-only',orig,'--','results/'+slug)
assert all(row.split()[1]=='0' for row in get('diff','--numstat','--cached',base).splitlines())
