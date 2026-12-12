from pathlib import Path
from subprocess import check_output
import sys,json
def git(*a):
    return check_output(["git",*a],text=True)
from scripts.check_readme_verification import parse_results
target=sys.argv[1]
pin='8ac112053fb17063d6a99d40d27e7b1806d963c1'
base='0d58854ecdddd27613c296d7b91265acef210c07'
tag="erdos-757-sidon-subsets"
day='docs/history-2026-12-12.md'
specs={
'README.md': ('- [Erdős’s minimum overlap problem]', 1, 1),
'CONTENTS.md': ('- **Erdős’s minimum overlap problem.', 1, 1),
'HISTORY.md': ('## 12 December 2026 — Planar path-pairability bounds', 0, 4),
'docs/verification.md': ('## Erdős’s minimum overlap problem', 0, 6),
'.github/workflows/verify.yml': ('        run: python3 -I -O -B results/erdos-36-minimum-overlap/verify.py', 1, 9),
'site/search-aliases.json': ('  "erdos-36-minimum-overlap":', 0, 1),
'docs/lean-status.md': ('| Erdős’s minimum overlap problem |',1,1),
'scripts/build_site.py': ('    "Erdős’s minimum overlap problem":',1,2)
}
dry=len(sys.argv)>2
for p,(key,inc,n) in specs.items():
    diff=git("diff","-U0",base,pin,"--",p).splitlines(keepends=True)
    assert not any(l.startswith('-') and not l.startswith('---') for l in diff)
    add=[l[1:] for l in diff if l.startswith('+') and not l.startswith('+++')]
    assert len(add)==n
    if p=='HISTORY.md':
        root=git('show',target+':'+p)
        assert day in root and tag not in root
        if not dry: Path(p).write_text(root)
        p=day
        add=[l.replace('](results/','](../results/') for l in add]
    orig=git('show',target+':'+p)
    assert tag not in orig
    lines=orig.splitlines(keepends=True)
    i,=[i+inc for i,l in enumerate(lines) if l.startswith(key)]
    if p=='scripts/build_site.py':
        j,=[j for j,l in enumerate(lines) if l.startswith('    "erdos-36-minimum-overlap":')]
        assert add[0].startswith('    "'+tag+'":')
        lines.insert(j,add.pop(0))
        if j<i:i+=1
    lines[i:i]=add
    content=''.join(lines)
    if p.endswith('json'): json.loads(content)
    if p.endswith('lean-status.md'): assert len(content.encode())<200*1024
    if p=='README.md':
        assert parse_results(orig)==parse_results(content)
        print('Preserved all',len(parse_results(orig)),'ranked items and verification marks')
    if not dry: Path(p).write_text(content)
    print(p,i,len(content.encode()))

