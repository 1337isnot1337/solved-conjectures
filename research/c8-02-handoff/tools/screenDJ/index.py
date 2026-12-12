from pathlib import Path
import sys, json
sys.path.insert(0,'scripts')
from check_readme_verification import parse_results

slug='triangle-free-independence-ratio'
p='results/'+slug
title='Davies–Jenssen–Perkins–Roberts independence ratio'

def before(name,match,extra):
 path=Path(name)
 content=path.read_text()
 assert extra not in content and content.count(match)==1, (name,content.count(match))
 path.write_text(content.replace(match,extra+match))
f=Path('README.md')
old=parse_results(f.read_text())
before('README.md','- [Erdős’s triangle-free bipartization conjecture]',f'''- [{title}]({p}/). The factor $`4/3`$ holds for triangle-free graphs with $`\\alpha(G)\\ge4n/35`$. The best guaranteed relative gain from enlarging a uniform independent set without deletions has order $`\\log\\log(n/\\alpha)/\\log(n/\\alpha)`$ as $`n/\\alpha`$ grows.
''')
assert old==parse_results(f.read_text())
print('Ranked entries unchanged',len(old))
before('CONTENTS.md','- **Erdős’s triangle-free bipartization conjecture (partial).**',f'''- **[{title}]({p}/) (partial).** For triangle-free graphs with independence number $`a`$ and uniform mean $`m`$, the [residual graph argument]({p}/PROOF.md) proves $`289m\\lt n+208a`$. It gives the proposed ratio for $`a/n\\ge4/35`$ and a local extension at all positive activities. A [large-girth construction]({p}/LIMIT.md) determines the order of the best gain without deletions. The full ratio remains open. [Author checks]({p}/AUDIT.md) and [exact enumeration]({p}/check.py). No Lean verification.

''')
before('docs/lean-status.md','| Strong colorability at fixed partition width |',f'| {title} | Not formalized | [Written partial theorems](../{p}/) and [finite checks](../{p}/check.py) |\n')
assert Path('docs/lean-status.md').stat().st_size < 200*1024
before('docs/verification.md','## Strong colorability at fixed partition width\n',f'''## {title}

Run `python3 -I -B {p}/check.py` from the repository root. It checks the [residual graph identities and linear bound](../{p}/PROOF.md) through six vertices and compares the joint random graph counts in the [large-girth argument](../{p}/LIMIT.md) with direct enumeration at order five. The asymptotic proof uses Frieze's theorem. See the [scope notes](../{p}/AUDIT.md).

''')
before('scripts/build_site.py','    "strong-colorability": "Graph theory and discrete geometry",',f'    "{slug}": "Graph theory and discrete geometry",\n')
before('scripts/build_site.py','    "Strong colorability at fixed partition width": "strong-colorability",',f'    "{title}": "{slug}",\n')
before('site/search-aliases.json','  "strong-colorability":',f'  "{slug}": ["Davies Jenssen Perkins Roberts", "DJPR Conjecture 1", "arXiv:1606.01043", "triangle-free graphs", "average independent set size", "maximum to mean ratio", "hard-core model", "large girth", "occupancy fraction"],\n')
before('.github/workflows/verify.yml','      - name: Check local search for partial independent transversals\n',f'''      - name: Check residual independent sets and planted pair counts
        run: python3 -I -B {p}/check.py
''')
before('docs/history-2026-12-12.md','## 12 December 2026 — Sharp occupancy at every activity\n',f'''## 12 December 2026 — Keeping a uniform independent set

The [triangle-free independence ratio](../{p}/) satisfies the proposed bound when the independence number is at least four thirty-fifths of the order. The local extension gives a gain at every density. The [large-girth examples](../{p}/LIMIT.md) determine the best possible order of improvement for methods that keep the sample. The general conjecture remains open.

''')
before('HISTORY.md','[hard-core occupancy](results/davies-kang-occupancy/)',f'[independence ratios]({p}/), ')
print('History payload',len(json.dumps({'mode':'gfm','text':Path('HISTORY.md').read_text()})))
print('Status bytes',Path('docs/lean-status.md').stat().st_size)
