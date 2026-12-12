from pathlib import Path
def change(path, before, after):
    f=Path(path)
    s=f.read_text()
    assert s.count(before) == 1, path
    f.write_text(s.replace(before,after))

change('CONTENTS.md', 'Proves Conjectures 7 and 11 of Chuet, Dai, Ouyang and Pirot. For sufficiently large', 'Proves Conjectures 7 and 11 of Chuet, Dai, Ouyang and Pirot and [Cranston’s list extension](results/proper-conflict-free-coloring/LIST.md). Both bounds hold from arbitrary lists. For sufficiently large')
change('CONTENTS.md', '[Checks](results/proper-conflict-free-coloring/check.py)', '[Checks](results/proper-conflict-free-coloring/check.py) · [List audit](results/proper-conflict-free-coloring/LIST-AUDIT.md)')
change('CONTENTS.md', '1\\le h\\le b\\sqrt{\\Delta}', '1\\le h\\le b\\Delta')
change('HISTORY.md', 'A common [partial coloring argument](results/proper-conflict-free-coloring/PROOF.md) preserves many singleton colors on large sets.', 'A common [partial coloring argument](results/proper-conflict-free-coloring/PROOF.md) preserves many singleton colors on large sets. The [list proof](results/proper-conflict-free-coloring/LIST.md) answers Cranston’s extension after Conjecture 47 and gives both bounds for arbitrary lists. [List source and audit](results/proper-conflict-free-coloring/LIST-AUDIT.md).')
change('docs/lean-status.md', 'of Conjectures 7 and 11. [Author audit and finite checks](../results/proper-conflict-free-coloring/AUDIT.md).', 'of Conjectures 7 and 11. [List extension](../results/proper-conflict-free-coloring/LIST.md). [Ordinary](../results/proper-conflict-free-coloring/AUDIT.md) and [list](../results/proper-conflict-free-coloring/LIST-AUDIT.md) audits and finite checks.')
change('docs/verification.md', 'See the [source comparison and author audit](../results/proper-conflict-free-coloring/AUDIT.md).', '''See the [source comparison and author audit](../results/proper-conflict-free-coloring/AUDIT.md).

For the [list extension](../results/proper-conflict-free-coloring/LIST.md) run `python3 -I -B results/proper-conflict-free-coloring/check_lists.py` to check savings in the first trial, singleton counts in disjoint blocks and survival under adaptive proposals. See the [list audit](../results/proper-conflict-free-coloring/LIST-AUDIT.md).''')
change('site/search-aliases.json', '"Cranston Conjecture 47", "singleton colors in neighborhoods"', '"Cranston Conjecture 47", "Cranston list extension", "proper conflict-free choosability", "singleton colors in neighborhoods"')
change('.github/workflows/verify.yml', '        run: python3 -I -B results/proper-conflict-free-coloring/check.py', '''        run: |
          python3 -I -B results/proper-conflict-free-coloring/check.py
          python3 -I -B results/proper-conflict-free-coloring/check_lists.py''')
