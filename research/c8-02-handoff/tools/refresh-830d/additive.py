import re,os,sys,subprocess as sp
from pathlib import Path
def g(*args):return sp.check_output(["git",*args],text=True)
targets={
'pub':('767b8dd28','triangle-free-correspondence-packing','erdos-584-strong-c6'),
'pubclique':('b288fee38','clique-free-correspondence-packing','erdos-general-position-pinned-distances'),
'pubpc':('bbfb183a0','proper-conflict-free-coloring','erdos-917-critical-graphs'),
'pubstrong':('491c17a1f','strong-colorability',None),
'pub616':('94dd69475','erdos-616-local-transversals',None)}
head,slug,after=targets[Path.cwd().name]
base=sys.argv[1]
orig=g("merge-base",head,"830dca49c").strip()
def read(r,f):return g('show',r+':'+f)
def ranks(r):
 t=read(r,'README.md').split('## Results\n\n',1)[1].split('\n\n',1)[0].splitlines()[2:]
 rows=[[s.strip() for s in line.split('|')[1:-1]] for line in t]
 assert all(len(row)==4 for row in rows)
 return [(int(p.split('.')[0].strip('*')),p.split('** ',1)[1],q) for j in (0,2) for row in rows for p,q in [row[j:j+2]] if p]
def table(doc):
 entries=ranks(base)
 k=next(k for k,(_,s,q) in enumerate(entries) if '(results/'+after+'/)' in s)+1
 _,t,u=next((a,b,c) for a,b,c in ranks(head) if '(results/'+slug+'/)' in b)
 assert not any('/'+slug+'/' in s for _,s,q in entries)
 r=entries[k-1][0]
 print('rank',r,'position',k+1,'between',entries[k-1][1],entries[k][1])
 result=[(a+(a>r),b,c) for a,b,c in entries]
 result.insert(k,(r,t,u))
 cells=[f'**{a}.** {b} | {c}' for a,b,c in result]
 n=(len(cells)+1)//2
 block='\n'.join('| '+a+' | '+b+' |' for a,b in zip(cells[:n],cells[n:]+[' | ']))
 header,body=doc.split('## Results\n\n',1)
 old,extra=body.split('\n\n',1)
 return header+'## Results\n\n'+'\n'.join(old.splitlines()[:2])+'\n'+block+'\n\n'+extra
dct={}
for f in g('diff','--name-only',orig,head,'--',':!results').splitlines():
 doc=read(base,f)
 if after and f=='README.md':
  dct[f]=table(doc);continue
 origdoc=read(orig,f).splitlines(keepends=True)
 lines=doc.splitlines(keepends=True)
 delta=g("diff","-U0",orig,head,"--",f).splitlines(keepends=True)
 for di,line in enumerate(delta):
  if not line.startswith('@@ '):continue
  m=re.match(r'@@ -(\d+),0 \+\d+(?:,(\d+))? @@',line)
  assert m,line
  o=int(m[1]);a=delta[di+1:di+1+int(m[2] or '1')]
  assert all(b.startswith('+') for b in a)
  a=[b[1:] for b in a]
  assert ''.join(a) not in doc
  if f=='HISTORY.md':i=next(j for j,v in enumerate(lines) if v.startswith('## '))
  elif f=='site/search-aliases.json':i=1
  elif f=='.github/workflows/verify.yml':i=next(j for j,v in enumerate(lines) if v.startswith('      - name: '))
  elif f=='scripts/build_site.py':i=lines.index(next(v for v in reversed(origdoc[:o]) if v.startswith(('PARTIAL_CATEGORIES = {','STATUS_LABEL_SLUGS = {'))))+1
  elif f=='CONTENTS.md' and after:i=next(j for j,v in enumerate(lines) if j>lines.index('## Partial results on open problems\n') and v.startswith('## '))
  elif f=='docs/verification.md' and after:i=lines.index('## Duke–Erdős–Rödl’s strong six-cycle problem\n')
  elif f=='docs/lean-status.md' and after:i=next(j for j,v in enumerate(lines) if v.startswith('| Erdős’s nine-color critical graph conjecture |'))
  elif lines.count(origdoc[o])==1:i=lines.index(origdoc[o])
  elif lines.count(origdoc[o-1])==1:i=lines.index(origdoc[o-1])+1
  else:raise RuntimeError((f,origdoc[o][:90]))
  print(f,i,lines[i][:36].strip())
  lines[i:i]=a
 dct[f]=''.join(lines)
assert len(dct)==8
for f,t in dct.items():Path(f).write_text(t)
