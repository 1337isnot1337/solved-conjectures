from pathlib import Path
from subprocess import check_output as call
import json
def git(*args):
    return call(['git', *args], text=True)
tag = 'erdos-757-sidon-subsets'
specs = {
'README.md': ('- [Erdős’s minimum overlap problem]', 1, 195, 1),
'CONTENTS.md': ('- **Erdős’s minimum overlap problem.', 1, 40, 1),
'HISTORY.md': ('## 12 December 2026 — Proofs, counterexamples', 0, 3, 4),
'docs/verification.md': ('## Erdős’s minimum overlap problem', 0, 495, 6),
'.github/workflows/verify.yml': ('        run: python3 -I -O -B results/erdos-36-minimum-overlap/verify.py', 1, 454, 9),
'site/search-aliases.json': ('  "erdos-36-minimum-overlap":', 0, 22, 1),
'docs/lean-status.md': ('| Erdős’s minimum overlap problem |',1,0,0),
'scripts/build_site.py': ('    "Erdős’s minimum overlap problem":',1,0,0)
}
for p,(key,inc,s,n) in specs.items():
    orig=git('show','MERGE_HEAD:'+p)
    assert tag not in orig
    lines=orig.splitlines(keepends=True)
    i,=[i+inc for i,l in enumerate(lines) if l.startswith(key)]
    if n:
        add=git('show','aa29a4fd2:'+p).splitlines(keepends=True)[s-1:s-1+n]
        assert tag in ''.join(add)
    elif p.endswith('lean-status.md'):
        add=['| Erdős’s Sidon subset problem | Not formalized | [Written lower bound](../results/erdos-757-sidon-subsets/TRANSFER.md) with [finite checks](../results/erdos-757-sidon-subsets/REVIEW.md). The exact constant remains open. |\n']
    else:
        add=['    "Erdős’s Sidon subset problem": "erdos-757-sidon-subsets",\n']
        j,=[j for j,line in enumerate(lines) if line.startswith('    "erdos-36-minimum-overlap":')]
        lines.insert(j,lines[j].replace('erdos-36-minimum-overlap',tag))
        if j<i:i+=1
    lines[i:i]=add
    Path(p).write_text(''.join(lines))
    if p.endswith('json'): json.loads(Path(p).read_text())
    if p.endswith('lean-status.md'): assert Path(p).stat().st_size<200*1024
    print(p, i)
from scripts.check_readme_verification import parse_results
assert parse_results(git('show','MERGE_HEAD:README.md'))==parse_results(Path('README.md').read_text())
print('Preserved all',len(parse_results(Path('README.md').read_text())),'ranked items and verification marks')

