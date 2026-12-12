from pathlib import Path
import sys,subprocess as sp,json,os,shutil,re
here=Path(__file__).resolve().parent
sys.path.insert(0,'.')
from scripts.check_readme_verification import cells,parse_results
def get(*args):return sp.check_output(['git',*args]).strip().decode()
base=get('rev-parse','origin/main')
assert get('rev-parse','HEAD')==base
assert not get('status','--porcelain')
print('Publication base',base,flush=True)
slug='erdos-197-two-set-permutations'
label='Erdős–Graham’s two-set permutation problem'
d=Path('results')/slug
assert not d.exists()
for file in ['README.md','CONTENTS.md','docs/lean-status.md','scripts/build_site.py','site/search-aliases.json']:
 t=Path(file).read_text()
 assert slug not in t and not re.search(r'Erd[oő]s (?:problem |#)?197\b|two-set permutation problem|aa-34-1-81-90',t,flags=re.I),file
readme=Path('README.md').read_text()
old=parse_results(readme)
start=readme.index('| Problem | Lean verification status | Problem | Lean verification status |')
end=readme.index('\n\n',start)
table=readme[start:end].splitlines()
rows=[cells(x) for x in table[2:]]
items=[(r[j],r[j+1]) for j in [0,2] for r in rows if r[j]]
assert len(items)==len(old)
idx,=[i for i,x in enumerate(old) if x[1]=='erdos-66-logarithmic-bases']
idx+=1
rank=old[idx-1][0]
assert old[idx][0]==rank
print('Insertion',idx+1,'neighbors',old[idx-1:idx+1],flush=True)
newlist=[]
for i,(link,icon) in enumerate(items):
 if i==idx:newlist.append((f'**{rank}.** [{label}](results/{slug}/)','⬜'))
 past=old[i][0]
 if past>rank:
  prefix=f'**{past}.** '
  assert link.startswith(prefix)
  link=f'**{past+1}.** '+link[len(prefix):]
 newlist.append((link,icon))
size=(len(newlist)+1)//2
body=[]
for i in range(size):
 a,b=newlist[i]
 c,e=newlist[i+size] if i+size<len(newlist) else ('','')
 body.append(f'| {a} | {b} | {c} | {e} |')
updated=readme[:start]+'\n'.join(table[:2]+body)+readme[end:]
new=parse_results(updated)
expected=[(k+int(k>rank),s,e) for k,s,e in old]
assert new==expected[:idx]+[(rank,slug,'⬜')]+expected[idx:]
assert [x[0].split('** ',1)[1] for x in items]==[x[0].split('** ',1)[1] for i,x in enumerate(newlist) if i!=idx]
Path('README.md').write_text(updated)
def insert(filename,key,text):
 p=Path(filename);t=p.read_text()
 assert t.count(key)==1,(filename,key,t.count(key))
 p.write_text(t.replace(key,text+key))
insert('CONTENTS.md','| [Erdős’s logarithmic representation problem]',f'''| [{label}]({d}/) | Erdős 197 has a negative answer. Two one-sided lists covering every positive integer must contain a monotone three-term arithmetic progression in at least one list. Three lists suffice by Davis, Entringer, Graham and Simmons. | Not formalized | [Written proof]({d}/) · [Sources and author audit]({d}/AUDIT.md) · [Finite checks]({d}/check_phase.py) |
''')
insert('docs/lean-status.md','| Erdős’s logarithmic representation problem |',f'''| {label} | Not formalized | [Written negative answer](../{d}/) to Erdős 197, with an [author audit](../{d}/AUDIT.md) and supplementary finite checks. No independent review. |
''')
insert('scripts/build_site.py','    "Erdős’s logarithmic representation problem": ',f'    "{label}": "{slug}",\n')
aliases=['Erdős problem 197','Erdos 197','Erdős–Graham','Davis Entringer Graham Simmons','Concluding remark 3','10.4064/aa-34-1-81-90','3-permutable sets','3AP-free permutations','monotone arithmetic progressions','two lists','two-set partition']
insert('site/search-aliases.json','  "erdos-611-clique-transversals": ',f'  "{slug}": '+json.dumps(aliases,ensure_ascii=False)+',\n')
json.load(open('site/search-aliases.json'))
insert('docs/verification.md','## Erdős’s logarithmic representation problem',f'''## {label}

Run `python3 -I -B {d}/check_phase.py` with Python 3.12 or later and assertions enabled. It checks the two packing identities on cell partitions, the parity and path arguments on finite inputs, reflected offsets, the paired equality bound and odd comparisons on 13 positions. See the [author audit and exact counts](../{d}/AUDIT.md). The [proof](../{d}/) treats arbitrary one-sided enumerations and does not depend on these finite checks.

''')
insert('.github/workflows/verify.yml','      - name: Check the field and quotient identities for Erdős 66',f'''      - name: Check finite comparisons in the two-list proof for Erdős 197
        run: python3 -I -B {d}/check_phase.py
''')
history='HISTORY.md'
entry=f'''## 12 December 2026 — Erdős 197

[Three lists are necessary](results/{slug}/) to avoid monotone three-term progressions.

'''
if len(Path(history).read_bytes())+len(entry.encode())>=399990:
 history='docs/history-2026-12-12.md'
 entry=entry.replace('](results/','](../results/')
print('History location',history,flush=True)
key=next(x for x in Path(history).read_text().splitlines() if x.startswith('## 12 December 2026 — ') and ('sumsets' in x.lower() or 'Ulam decompositions' in x))
insert(history,key,entry)
shutil.copytree(here/'out',d)
t=(d/'AUDIT.md').read_text()
h='Run `python3 check_phase.py`'
assert t.count(h)==1
t=t.replace(h,(here/'proofcheck.md').read_text()+'\n## Supplementary checks\n\n'+h)
t=t.replace('of a\n  reduction to finite orders with rank bounds.', 'of a\n  reduction to finite orders with rank bounds.')
t=t.replace('The Omega all-residues gadget concerns the restricted order', '''Further matches included the [Lopez](https://github.com/Alex-lop/erdos-195-197-paper),
  [Park](https://github.com/parksumin1017/erdos197-notes) and
  [Li](https://github.com/crabsatellite/erdos-197-residue-deficits)
  partial results. The Omega all-residues gadget concerns the restricted order''')
(d/'AUDIT.md').write_text(t)
# Keep the central compactness reference on its original source.
m=d/'MODEL.md'
m.write_text(m.read_text().replace('the oscillation analysis](background/oscillation/orders.md)','the earlier oscillation analysis](https://github.com/1337isnot1337/solved-conjectures/blob/59f510494/research/erdos-197-two-set-permutations/oscillation/orders.md)'))
print('Preserved',len(old),'prior rows and added',new[idx],flush=True)
