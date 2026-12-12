from pathlib import Path

slug = "komornik-upper-gaps"
p = Path('results') / slug


def replace(path, old, new):
    path = Path(path)
    s = path.read_text()
    assert s.count(old) == 1, (path, old, s.count(old))
    path.write_text(s.replace(old, new))


def add_line(path, match, extra):
    rows = [line for line in Path(path).read_text().splitlines() if match in line]
    assert len(rows) == 1, (path, match, len(rows))
    replace(path, rows[0], rows[0] + extra)


extra = ("**Every interior point without exact overlaps.** If $`1\\lt q\\lt(1+\\sqrt5)/2`$ and distinct binary words of the same length give distinct finite sums, then **every** $`x\\in(0,1/(q-1))`$ has a binary expansion containing all finite words. This includes all rational and transcendental bases in the interval. The [proof](universal-expansions.md) bounds how much a porous set grows when translated by finitely many shifts. It gives approximation after a bounded choice of rescalings. The gap conjecture requires approximation at the original scale.\n\n")
replace(p/'README.md', '**What remains open.**', extra+'**What remains open.**')
replace(p/'README.md', ' and [five signed words](check-sparse.py).', ', [five signed words](check-sparse.py) and [the translation and branching examples](check-universal.py).')
add_line('README.md', '[Komornik’s upper gap conjecture](results/komornik-upper-gaps/)', ' Below the golden ratio, every interior point has a universal expansion when the base has no exact binary overlaps.')
replace('CONTENTS.md', 'The pointwise claim up to the golden ratio remains open. [Proof, scope and checks](results/komornik-upper-gaps/)', 'At every base between one and the golden ratio without exact overlaps, [every interior point has a universal expansion](results/komornik-upper-gaps/universal-expansions.md). The pointwise gap claim up to the golden ratio remains open. [Proof, scope and checks](results/komornik-upper-gaps/)')
replace('docs/lean-status.md', 'Scaled-spectrum dichotomy, square-Pisot case and almost-everywhere binary theorem.', 'Scaled spectra, upper gaps and universal expansions without exact overlaps.')
add_line('docs/history-2026-12-12.md', '[Komornik’s upper gaps](../results/komornik-upper-gaps/)', '\n\nA [translation bound for porous sets](../results/komornik-upper-gaps/universal-expansions.md) gives a universal expansion for every interior point below the golden ratio when the base has no exact binary overlaps. This addresses a consequence of the gap conjecture. The [finite checks](../results/komornik-upper-gaps/check-universal.py) test the branching and counting steps.')
for f in ('docs/verification.md','.github/workflows/verify.yml'):
    old = 'python3 -I -B results/komornik-upper-gaps/check-sparse.py'
    add_line(f, old, '\n'+('          ' if f.endswith('.yml') else '')+old.replace('sparse','universal'))
replace('docs/verification.md', 'a common interval of admissible means. The linked written proofs', 'a common interval of admissible means. The fourth checks two entire intervals of starting values and 15,345 finite sumsets for the [universal expansion theorem](../results/komornik-upper-gaps/universal-expansions.md). The linked written proofs')
