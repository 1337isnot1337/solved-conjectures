from pathlib import Path
import sys,os,re,json,shutil,subprocess
sys.path.insert(0,"scripts")
from check_readme_verification import parse_results,cells
from check_lean_docs import ROOT,repair_document,check_document
s="cosimple-zonotope-containment"
name="Blanco–Criado–Santos on cosimple zonotope containment"
w=Path(os.environ['W'])
q=w/"repo"/"research"/s
dest=Path("results")/s
oldref=sys.argv[1] if len(sys.argv)>1 else "HEAD"
def old(fn):
 return subprocess.check_output(['git','show',oldref+":"+str(fn)],text=True)
def update(path,target,extra,after=False):
 path=Path(path)
 raw=path.read_text()
 if extra+'\n' in raw:return
 lines=raw.splitlines(keepends=True)
 idx,=[i for i,line in enumerate(lines) if line.startswith(target)]
 lines.insert(idx+int(after),extra+'\n')
 path.write_text(''.join(lines))
def insert(readme):
 ranks=parse_results(readme)
 prefix,body=readme.split("\n## Results\n")
 gap=body[:len(body)-len(body.lstrip('\n'))]
 table,post=body[len(gap):].split('\n\n',1)
 lines=table.splitlines()
 halves=[[cells(x)[i:i+2] for x in lines[2:] if cells(x)[i]] for i in [0,2]]
 pairs=halves[0]+halves[1]
 assert len(pairs)==len(ranks)
 position=next(i for i,x in enumerate(ranks) if x[1]=='langi-wang-convex-tiling')+1
 assert ranks[position][1]=='kovalev-lipschitz-clustering'
 rank=ranks[position-1][0]
 assert ranks[position][0]==rank
 pairs.insert(position,[f'**{rank}.** [{name}](results/{s}/)','⬜'])
 for i,pair in enumerate(pairs):
  r=int(pair[0].split('**')[1][:-1])
  if r>rank:pair[0]=pair[0].replace(f'**{r}.**',f'**{r+1}.**',1)
 mid=(len(pairs)+1)//2
 if len(pairs)%2:pairs.append(['',''])
 rows=['| '+' | '.join(a+b)+' |' for a,b in zip(pairs[:mid],pairs[mid:])]
 result=prefix+'\n## Results\n'+gap+'\n'.join(lines[:2]+rows)+'\n\n'+post
 new=parse_results(result)
 assert new[position]==(rank,s,'⬜')
 assert [(a+int(a>rank),b,c) for a,b,c in ranks]==[r for r in new if r[1]!=s]
 pattern=r'\[([^]]+)\]\(results/([^/\s]+)/\)'
 assert sorted(re.findall(pattern,readme))==sorted(x for x in re.findall(pattern,result) if x[1]!=s)
 print('Ranks',len(ranks),'->',len(new),new[position-1:position+2])
 return result
readme=Path("README.md")
readme.write_text(insert(old(readme)))
if len(sys.argv)>2:sys.exit()
dest.mkdir(exist_ok=True)
for n in ['PROOF.md','AUDIT.md','check.py']:shutil.copyfile(q/n,dest/n)
shutil.copyfile(w/'zc/README.md',dest/'README.md')
update('CONTENTS.md','| [Loneliness on a fixed relation hyperplane]',f'| [{name}](results/{s}/) | A 36-dimensional cosimple lattice zonotope with 38 generators contains no strong lonely runner zonotope of the same dimension, even up to translation. Examples minimal under full-dimensional cosimple containment exist with any generator excess of at least two. | Not formalized | [Proof](results/{s}/PROOF.md) · [Audit](results/{s}/AUDIT.md) · [Grid check](results/{s}/check.py) |')
update('CONTENTS.md','- Y. Zhang, *Tight instances of the Lonely Runner Conjecture*','- Mónica Blanco, Francisco Criado and Francisco Santos, [*Coloopless zonotopes and counterexamples to the Shifted Lonely Runner Conjecture*](https://arxiv.org/abs/2603.24784v4), Question 1.17, Proposition 4.9 and Corollary 4.10. [Journal record](https://doi.org/10.1007/s13163-026-00609-0).')
update('docs/lean-status.md','| Lángi–Wang’s disk-average question',f'| {name} | Not formalized | [Written proof and grid checks](../results/{s}/). |',True)
update('scripts/build_site.py','    "Lángi–Wang’s disk-average question',f'    "{name}": "{s}",',True)
update('site/search-aliases.json','  "betermin-fcc-bcc-cold-spots": [','  "' + s + '": [\n    "Mónica Blanco Francisco Criado Francisco Santos",\n    "Question 1.17",\n    "strong lonely runner zonotope",\n    "sLR zonotope lattice containment",\n    "Lonely Vector Property Gale dual",\n    "arXiv:2603.24784",\n    "10.1007/s13163-026-00609-0"\n  ],')
json.loads(Path('site/search-aliases.json').read_text())
update('.github/workflows/verify.yml','        run: python3 results/langi-wang-convex-tiling/check_sectors.py',f'      - name: Check the cosimple zonotope grid and short relations\n        run: python3 -I -O -B results/{s}/check.py',True)
update('docs/verification.md','## Circular windows in convex tilings',f'## Cosimple zonotope containment\n\nRead the [width and grouping proof](../results/{s}/PROOF.md). Run `python3 -I -O -B results/{s}/check.py` with standard Python to cross-check the grid of half-sides 3 and 5. The [audit](../results/{s}/AUDIT.md) explains the 530 triples, the coverage of all 76 signed points and the exclusion of primitive differences with at most two ordered representations. The proof for arbitrary generator excess is entirely analytic.\n'.replace("entirely analytic","independent of computation"))
update('docs/history-2026-12-12.md','## 12 December 2026 — Gyárfás’s five-vertex bound',f'## 12 December 2026 — Cosimple zonotope containment\n\nA [36-dimensional example](../results/{s}/) gives a negative answer to Blanco, Criado and Santos’s [Question 1.17](https://arxiv.org/abs/2603.24784v4). The [proof](../results/{s}/PROOF.md) uses their rectangular Gale diagram and a new width argument that applies to arbitrary lattice subzonotopes. Larger boxes give minimal examples with arbitrarily many generators beyond the dimension. The [source and proof audit](../results/{s}/AUDIT.md) records the finite checks and the absence of independent review or Lean verification.\n')
for p in [readme,Path('CONTENTS.md'),Path('docs/lean-status.md'),Path('docs/verification.md'),Path('docs/history-2026-12-12.md'),*dest.glob('*.md')]:
 t=p.read_text()
 errors=list(check_document(ROOT,p,t))
 if errors:print(p,errors[:4]);sys.exit(1)
print("Status bytes",Path('docs/lean-status.md').stat().st_size)

