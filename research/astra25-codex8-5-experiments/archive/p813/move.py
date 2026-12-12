#!/usr/bin/env python3
from difflib import SequenceMatcher
from subprocess import check_output as out
from pathlib import Path
import sys,re
def git(*arg): return out(('git',)+arg).decode().splitlines(keepends=True)
start='31000251cb8274f14ae8edd108c3492db8fa0092'
pub='6b3dc0d462c756f7f0accad42c961a0def3942c8'
for path in ['.github/workflows/verify.yml','docs/verification.md','HISTORY.md','scripts/build_site.py','site/search-aliases.json']:
 old=git('show',start+'^:'+path)
 ours=git('show',start+':'+path)
 future=git('show',pub+':'+path)
 assert old!=ours
 added=[p for p in SequenceMatcher(None,old,ours,autojunk=False).get_opcodes() if p[0]!='equal']
 outbuf=list(old)
 for op,i,j,r,s in reversed(added):
  assert op=='insert',(op,i,j,r,s)
  def ok(x):
   a=old[x]
   if path.endswith('.md'):
    return a.startswith('## ') and (path!='HISTORY.md' or (x>4 and '11 December' in a))
   if path.endswith('.yml'):return a.startswith('      - name:')
   if path.endswith('.json'):return a.startswith('  "')
   if path.endswith('.py'):
    if 'Graph theory' in ours[r]:return 113<=x<=123 and '"Graph theory' in a
    else:return 145<=x<=373 and a.startswith('    "') and 'Erdős' in a
  def priority(x):
   dist=abs(x-i)
   if path.endswith('.json'):return (0 if '"erdos-' in old[x] else 1,abs(x-65))
   if path.endswith('verification.md'):return (0 if x>i else 1,dist)
   return (dist,x)
  opts=[x for x in range(2,len(old)-1) if ok(x) and ''.join(old[x-2:x+2]) in ''.join(future)]
  assert opts,(path,i)
  x=min(opts,key=priority)
  print(path,'slot',i,'to',x,old[x].strip()[:75])
  outbuf[x:x]=ours[r:s]
 assert sorted(ours)==sorted(outbuf)
 if '--apply' in sys.argv:
  q=Path(path)
  assert q.read_text()==''.join(ours)
  q.write_text(''.join(outbuf))
