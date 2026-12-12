import os,shutil,sys,subprocess
from pathlib import Path
sys.path.insert(0,'scripts')
from check_readme_verification import parse_results
src=Path(os.environ['W'])/'repo/research/erdos-triangle-free-bipartization'
res=Path('results/erdos-23-vega')
for base in ('THREE-COLOUR-IMBALANCE-MOMENTS.md','THREE-COLOURS.md','THREE-COLOUR-AUDIT.md','check_three_colours.py','three_colours.json'):
    shutil.copyfile(src/base,res/base)
def replace(path,a,b):
    p=Path(path)
    t=p.read_text()
    assert t.count(a)==1,(path,a)
    p.write_text(t.replace(a,b))
for f in ('ROW-BALANCED-THREE-CUT.md','FOUR-COLOUR-SWITCHING.md'):
    replace(res/'THREE-COLOUR-IMBALANCE-MOMENTS.md','('+f,'(https://github.com/1337isnot1337/solved-conjectures/blob/233024dd5f8f5ea685c682c736230a87372614a8/research/erdos-triangle-free-bipartization/'+f)
prior=parse_results(Path('README.md').read_text())
replace('README.md','The sharp weighted bound holds for all four Vega families and all homomorphic preimages, allowing arbitrary missing template edges. The full conjecture remains open. [Independent review](results/erdos-23-vega/REVIEW.md)','The sharp weighted bound holds for every [three-colourable triangle-free graph](results/erdos-23-vega/THREE-COLOURS.md) and for [all four Vega families and their homomorphic preimages](results/erdos-23-vega/PROOF.md). The full conjecture remains open.')
assert prior==parse_results(Path('README.md').read_text())
print(len(prior),'ranked entries unchanged')
replace('CONTENTS.md','The sharp weighted bound holds for all four Vega families and all homomorphic preimages, allowing arbitrary missing template edges. The full conjecture remains open. [Written proof and independent review](results/erdos-23-vega/).','The sharp weighted bound holds for all [three-colourable triangle-free graphs](results/erdos-23-vega/THREE-COLOURS.md) by a six-draw certificate with [exact checks](results/erdos-23-vega/THREE-COLOUR-AUDIT.md) and no independent review. The [independently reviewed Vega proof](results/erdos-23-vega/) covers all four families and homomorphic preimages, allowing arbitrary missing template edges. The full conjecture remains open.')
old='## Erdős’s triangle-free bipartization conjecture (Vega partial theorem)'
new='## Erdős’s triangle-free bipartization conjecture (three-colour and Vega partial theorems)'
for f in ('docs/lean-status.md','docs/verification.md'):
    replace(f,old,new)
replace('docs/lean-status.md','Independent AI review of a written proof. No Lean formalization is registered or claimed. [Proof and review](../results/erdos-23-vega/).','No Lean formalization. The [three-colour theorem](../results/erdos-23-vega/THREE-COLOURS.md) uses an exact computer-assisted proof with author checks. The [Vega proof](../results/erdos-23-vega/PROOF.md) has [independent AI review](../results/erdos-23-vega/REVIEW.md).')
replace('docs/verification.md','Read the [written proof](../results/erdos-23-vega/PROOF.md) and [independent mathematical review](../results/erdos-23-vega/REVIEW.md). Run `python3 results/erdos-23-vega/verify.py` for exact scalar checks. No graph-order search or Lean formalization is used.','''For the [three-colour proof](../results/erdos-23-vega/THREE-COLOURS.md), read the [switching estimates](../results/erdos-23-vega/THREE-COLOUR-IMBALANCE-MOMENTS.md) and run `python3 results/erdos-23-vega/check_three_colours.py` without optimization. The exact checker verifies strict negativity on 307 orbits of 622,995 coloured samples. The [audit](../results/erdos-23-vega/THREE-COLOUR-AUDIT.md) records the author checks and absence of independent review.

For the Vega theorem, read the [written proof](../results/erdos-23-vega/PROOF.md) and [independent mathematical review](../results/erdos-23-vega/REVIEW.md). Run `python3 results/erdos-23-vega/verify.py` for exact scalar checks. Neither result has a Lean formalization.''')
replace('HISTORY.md','## 11 December 2026 — Exact forbidden subset sums','''## 12 December 2026 — Erdős’s cut bound for all three-colourable triangle-free graphs

The [weighted three-colour theorem](results/erdos-23-vega/THREE-COLOURS.md) gives the sharp deletion bound without regularity or balance assumptions. Its [certificate and checks](results/erdos-23-vega/THREE-COLOUR-AUDIT.md) supplement the earlier Vega result. Author checks only, with no independent review or Lean verification. The unrestricted problem remains open.

## 11 December 2026 — Exact forbidden subset sums''')
replace('site/search-aliases.json','"Vega graphs", "triangle-free Max Cut"','"Vega graphs", "three-colourable triangle-free graphs", "3-colorable", "tripartite", "triangle-free Max Cut"')
replace('.github/workflows/verify.yml','      - name: Check the strong six-cycle construction','''      - name: Check the three-colour and Vega cut bounds for Erdos problem 23
        run: |
          python3 results/erdos-23-vega/check_three_colours.py
          python3 results/erdos-23-vega/verify.py
      - name: Check the strong six-cycle construction''')
(res/'README.md').write_text(r"""# Erdős's triangle-free bipartization conjecture

**Partial results.** The sharp weighted $`N^2/25`$ deletion bound holds on each of the following classes. Here $N$ denotes total vertex mass and edges have product weights. The unrestricted [Erdős Problem 23](https://www.erdosproblems.com/23) remains open. Neither result is counted as a solution of that conjecture. No Lean formalization or external refereeing.

## Three-colourable graphs

Every properly three-colourable triangle-free graph satisfies the bound, with no assumptions on the sizes of the colour classes or the degrees between them. A balanced five-cycle attains equality. The proof uses a finite certificate with exact arithmetic and has author checks only.

- [Proof of the three-colour theorem](THREE-COLOURS.md)
- [Switching estimates](THREE-COLOUR-IMBALANCE-MOMENTS.md)
- [Sources and checks](THREE-COLOUR-AUDIT.md)
- [Standalone verifier](check_three_colours.py) and [certificate](three_colours.json)

## Vega templates

The bound holds on every Vega template and all homomorphic preimages, for all template orders and arbitrary nonnegative vertex weights. For total mass one and edge mass at most $`4/25`$, the uniform bound is $`399/10000`$.

- [Written proof](PROOF.md)
- [Independent AI review and sources for the Vega theorem](REVIEW.md)
- [Exact rational arithmetic checks](verify.py)
""")
