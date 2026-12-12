from pathlib import Path
def change(path, before, after):
    f=Path(path)
    s=f.read_text()
    assert s.count(before) == 1, path
    f.write_text(s.replace(before,after))

r = 'results/proper-conflict-free-coloring'
rs = r + '/random'
s = f'[List audit]({r}/LIST-AUDIT.md)'
change('CONTENTS.md', s, s+f' · [Typical optimum and count law on random 4-regular graphs]({rs}/README.md) (partial at degree four)')
s = '## 12 December 2026 — Proper conflict-free coloring at large maximum degree'
change('HISTORY.md', s, f'''## 12 December 2026 — Proper conflict-free coloring on random quartic graphs

A [second-moment calculation and cycle conditioning]({rs}/README.md) give the limiting law for the number of four-colorings with a singleton in each open neighborhood. The optimum is four with probability tending to one in the uniform labeled simple 4-regular model. The worst-case five-color question remains open. [Scope and finite checks]({rs}/AUDIT.md)

'''+s)
s = f'[list](../{r}/LIST-AUDIT.md) audits and finite checks.'
change('docs/lean-status.md', s, s + f' [Random quartic graphs](../{rs}/README.md), written proof with exact checks.')
s = f'See the [list audit](../{r}/LIST-AUDIT.md).'
change('docs/verification.md', s, s+f'''

For [random quartic graphs](../{rs}/README.md) run `python3 -I -B {rs}/check.py` to check the rational Bernstein bounds, entropy constants, legal words and cycle traces. The [proof audit](../{rs}/AUDIT.md) distinguishes the finite checks from the limiting argument.''')
s = '"proper conflict-free choosability", "singleton colors in neighborhoods"'
change('site/search-aliases.json', s, s+', "odd coloring of random regular graphs", "random quartic graphs", "Caro Petruševski Škrekovski Conjecture 6.4"')
s = f'          python3 -I -B {r}/check_lists.py'
change('.github/workflows/verify.yml', s, s+f'\n          python3 -I -B {rs}/check.py')
