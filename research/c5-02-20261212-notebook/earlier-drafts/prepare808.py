from pathlib import Path
import json,re,sys,subprocess,os
w=Path(os.environ['W'])
sys.path.insert(0,str(Path('scripts').absolute()))
from check_readme_verification import cells, parse_results
sha=sys.argv[1]
assert re.fullmatch('[0-9a-f]{40}',sha)
slug='gyarfas-nearly-bipartite'
title='Gyárfás’s nearly bipartite graph conjecture'
result=Path('results')/slug
def once(s,a,b):
    assert s.count(a)==1,(a,s.count(a))
    return s.replace(a,b)
def replace(f,a,b):
    p=Path(f);p.write_text(once(p.read_text(),a,b))
def delete_partial(s):
    old,=[line for line in s.splitlines(True) if slug in line]
    assert old.startswith('- ') and '330 vertices' in old
    return once(s,old,'')
for f in ('PROOF.md','eleven.md','splits.md','AUDIT.md','check_splits.py','check_eleven.py'):
    s=subprocess.check_output(['git','show',f'{sha}:research/{slug}/{f}'],text=True)
    s=s.replace(f'python3 research/{slug}/',f'python3 results/{slug}/').replace('from the research root','from the repository root')
    (result/f).write_text(s)
(result/'README.md').write_text(once((w/'landing808.md').read_text(),'RESEARCH_SHA',sha))
replace(result/'finite.md','The theorem does not decide whether a counterexample exists.', 'This reduction by itself gives a size bound. The [five-vertex proof](PROOF.md) excludes such a counterexample.')
p=Path("README.md")
s=p.read_text()
orig=parse_results(s)
assert not any(k==slug for _,k,_ in orig)
s=delete_partial(s)
table=s.partition('\n## Results\n')[2].lstrip('\n').split('\n\n')[0]
rows=[cells(t) for t in table.splitlines()[2:]]
entries=[r[col:col+2] for col in (0,2) for r in rows if r[col]]
oldlabels=[(a.split(' ',1)[1],b) for a,b in entries]
assert len(entries)==len(orig)
i=next(i for i,(_,k,_) in enumerate(orig) if k=='erdos-917-critical-graphs')+1
rank=orig[i-1][0]
if i<len(orig) and orig[i][0]==rank:
    # Insert next to the same strong graph result without separating ties.
    pass
entries.insert(i,[f'**{rank}.** [{title}](results/{slug}/)','⬜'])
for index,(problem,status) in enumerate(entries):
    if index>i:
        old=orig[index-1][0]
        if old>rank:
            entries[index][0]=once(problem,f'**{old}.** ',f'**{old+1}.** ')
assert [(a.split(' ',1)[1],b) for j,(a,b) in enumerate(entries) if i!=j]==oldlabels
half=(len(entries)+1)//2
new=table.splitlines()[:2]
for j,left in enumerate(entries[:half]):
    right=entries[j+half] if j+half<len(entries) else ['','']
    new.append('| '+' | '.join(left+right)+' |')
s=once(s,table,'\n'.join(new))
after=parse_results(s)
assert [(k,v) for _,k,v in after if k!=slug]==[(k,v) for _,k,v in orig]
print(len(orig),'to',len(after),'rank around new row',after[i-2:i+2])
p.write_text(s)
p=Path('CONTENTS.md')
s=delete_partial(p.read_text())
first,=[x for x in s.splitlines() if '(results/erdos-584-strong-c6/)' in x and x.startswith('| ')]
line=f'| [{title}](results/{slug}/) | Every finite graph in which every set of $2t$ vertices contains $t$ independent vertices becomes bipartite after at most five vertex deletions. The bound is sharp. The proof uses a finite computation on projective embeddings. | ⬜ Not formalized | [Proof](results/{slug}/PROOF.md) · [Source audit](results/{slug}/AUDIT.md) · [Circuits](results/{slug}/check_eleven.py) · [Splits](results/{slug}/check_splits.py) |'
p.write_text(once(s,first,first+'\n'+line))
anchor='| Gyárfás’s planar degree-repetition problem |'
replace('docs/lean-status.md',anchor,f'| {title} | Not formalized | [Five-vertex bound](../results/{slug}/PROOF.md) for all nearly bipartite graphs. Written proof with essential finite [checks](../results/{slug}/AUDIT.md#reproduction). |\n'+anchor)
anchor='    "Gyárfás’s planar degree-repetition problem":'
replace('scripts/build_site.py',anchor,f'    "{title}": "{slug}",\n'+anchor)
anchor='  "erdos-gyarfas-abelian-covers":'
alias=['Gyarfas nearly bipartite','Fruit Salad Conjecture 1','10.37236/1293','Problems and memories Conjecture 10','five vertex deletion','odd cycle transversal','totally odd K4 subdivision','projective plane face-width']
replace("site/search-aliases.json",anchor,'  "'+slug+'": '+json.dumps(alias)+',\n'+anchor)
anchor='# History\n\n'
replace("HISTORY.md",anchor,anchor+f"""## 12 December 2026 — Gyárfás’s five-vertex bound

The [proof](results/{slug}/PROOF.md) extends the earlier [finite reduction](results/{slug}/finite.md) and [grid case](results/{slug}/grids.md) to all nearly bipartite graphs. A change of the contracted trees rules out the last boundary pattern. The [source and verification record](results/{slug}/AUDIT.md) describes the essential computation and the absence of independent review and Lean verification.

""")
p=Path('docs/verification.md')
s=p.read_text()
old,=[x for x in s.splitlines(True) if slug in x]
s=once(s,old,'')
s=once(s,'## Written results on eleven open problems',f'''## {title}

The [five-vertex proof](../results/{slug}/PROOF.md) uses the first two checks below. Run from the repository root with Python assertions enabled. The [audit](../results/{slug}/AUDIT.md) separates the computations from the geometric arguments.

| Command | What it checks |
| --- | --- |
| `python3 results/{slug}/check_eleven.py` | Four subdivision witnesses and 2,048 boundary words. |
| `python3 results/{slug}/check_splits.py` | Disk routings, 200,446 visits to normalized sets of splits, the seven surviving words and their path and parity checks. |
| `python3 results/{slug}/check_grid.py` | Earlier special case with 68 subdivisions, 408 paths and 136 forbidden patterns. |

## Written partial results on open problems''')
s=once(s,'The following checkers reproduce finite parts of five arguments.', 'The following checkers reproduce finite parts of these arguments.')
p.write_text(s)
p=Path('.github/workflows/verify.yml')
s=once(p.read_text(),'Check finite cases for five open-problem results','Check finite cases for four open-problem results')
old=f'          python3 results/{slug}/check_grid.py'
s=once(s,old,f"""      - name: Check Gyárfás's five-vertex bound and the earlier grid case
        run: |
          python3 results/{slug}/check_eleven.py
          python3 results/{slug}/check_splits.py
{old}""")
p.write_text(s)
