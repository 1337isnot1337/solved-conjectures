from pathlib import Path
import subprocess,sys
sys.path.insert(0,"scripts")
from check_readme_verification import parse_results
rp='results/erdos-644-two-point-transversals'
rs=rp+'/fixed-seven'
old=Path('README.md').read_text()
def edit(name,key,new):
 f=Path(name)
 s=f.read_text()
 assert s.count(key)==1,(name,s.count(key))
 f.write_text(s.replace(key,new))
def change_line(name,match,before,after):
 s=next(l for l in Path(name).read_text().splitlines() if match in l)
 assert before in s,(s,before)
 edit(name,s,s.replace(before,after))
change_line('README.md',rp,'The fixed-sample questions remain open.', f'For seven members, [the three-quarters bound]({rs}/README.md) holds asymptotically under a fixed number of additive score inequalities on blocks of sublinear size. Both general fixed-sample questions remain open.')
assert parse_results(old)==parse_results(Path("README.md").read_text())
print("Unchanged ranked entries",len(parse_results(old)))
change_line('CONTENTS.md',rp,'Problem 644 at seven',f'The [fixed-seven theorem]({rs}/README.md) gives the sharp leading coefficient $`3/4`$ for a fixed number of additive thresholds on arbitrary local scores when the largest block has sublinear size. [Scope and finite checks]({rs}/audit.md). Unrestricted Problem 644 at seven')
edit('HISTORY.md','## 12 December 2026 — Two-point transversals for growing samples',f"""## 12 December 2026 — Fixed seven with local scores

The [fixed-seven theorem]({rs}/README.md) gives a sharp asymptotic bound under additive threshold conditions with small blocks. Its proof uses a common deletion price, the Fano plane and a reserve of blocks for rounding. The general questions in Erdős 644 remain open. [Comparison and checks]({rs}/audit.md)

## 12 December 2026 — Two-point transversals for growing samples""")
change_line('docs/lean-status.md',rp,'Written large-sample theorem with finite checks.',f'Written large-sample theorem and [fixed-seven result with local scores](../{rs}/README.md), both with finite checks.')
s=next(l for l in Path('docs/verification.md').read_text().splitlines() if rp in l and 'check_large_sample.py' in l)
edit('docs/verification.md',s,s+f"""

For the [fixed-seven theorem](../{rs}/README.md), run `python3 -I -B {rs}/check.py` to check the slot patterns, local pricing inequalities and finite switches between tied deletion choices. [Scope and audit](../{rs}/audit.md)""")
s='        run: python3 -I -B '+rp+'/check_large_sample.py'
edit('.github/workflows/verify.yml',s,s+f"""
      - name: Check the seven-slot assignments and local scores
        run: python3 -I -B {rs}/check.py""")
change_line('site/search-aliases.json',rp.split('/')[-1],'"property (p,2)"','"property (p,2)", "property (7,2)", "seven members", "local score thresholds"')
edit(rp+'/README.md','## What remains open',r"""## A fixed sample of seven

A [separate theorem](fixed-seven/README.md) proves the leading coefficient $`3/4`$ when containment of a member is determined by $`d`$ additive score thresholds on disjoint blocks and $`d^2`$ times the largest block size is $`o(k)`$. In particular a block can have its own arbitrary hereditary system of permitted subsets. The argument balances three disjoint choices across seven slots and reserves a few blocks for rounding. [Source comparison and checks](fixed-seven/audit.md)

## What remains open""")
