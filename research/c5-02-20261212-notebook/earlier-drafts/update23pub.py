from pathlib import Path
def change(file,before,after):
 p=Path(file);s=p.read_text()
 assert s.count(before)==1,(file,before,s.count(before))
 p.write_text(s.replace(before,after))
d=Path('results/erdos-23-vega')
change('README.md','including their homomorphic preimages. The full conjecture remains open.', 'including their homomorphic preimages. It also holds whenever an [independent set carries at least half the weight](results/erdos-23-vega/LARGE-INDEPENDENT-SET.md). The full conjecture remains open.')
change('CONTENTS.md','Both additions have author checks only. The [independently reviewed Vega proof]', 'The same deletion bound holds with [at least half the weight on an independent set](results/erdos-23-vega/LARGE-INDEPENDENT-SET.md). In a hypothetical counterexample at unconstrained maximizing weights, [every independent set has less than 47 percent of the weight](results/erdos-23-vega/INDEPENDENCE.md). These additions have author checks only. The [independently reviewed Vega proof]')
change('HISTORY.md','Erdős’s cut bound for three colours or three dominating vertices','Erdős’s cut bound for three colours, three dominating vertices or a large independent set')
change('HISTORY.md','Both supplement the earlier Vega result.', 'The [half-weight case](results/erdos-23-vega/LARGE-INDEPENDENT-SET.md) covers an independent set carrying at least half the mass. A separate [47 percent cap](results/erdos-23-vega/INDEPENDENCE.md) applies at unconstrained maximizing weights above the target. These results supplement the earlier Vega result.')
for path in ['docs/verification.md','docs/lean-status.md']:
 change(path,'three-colour, domination and Vega partial theorems','three-colour, domination, independent set and Vega partial theorems')
change('docs/lean-status.md','Both have author checks only. The [Vega proof]', 'The [half-weight case](../results/erdos-23-vega/LARGE-INDEPENDENT-SET.md) and the [independence cap](../results/erdos-23-vega/INDEPENDENCE.md) have exact five-draw certificates. These additions have author checks only. The [Vega proof]')
change('docs/verification.md','For the Vega theorem, read the [written proof]', '''For the [independence cap](../results/erdos-23-vega/INDEPENDENCE.md) and the [half-weight theorem](../results/erdos-23-vega/LARGE-INDEPENDENT-SET.md), check the first variations separately. Only the former permits arbitrary residual weights at the extremal cost. Run `python3 results/erdos-23-vega/check_independence.py` and `python3 results/erdos-23-vega/check_large.py` without optimization. Both use all 469 orbits of 67,017 labelled states. The second tests two endpoint scores. See the [audit](../results/erdos-23-vega/INDEPENDENCE-AUDIT.md).

For the Vega theorem, read the [written proof]''')
change('.github/workflows/verify.yml','Check the three-colour and Vega cut bounds for Erdos problem 23','Check the cut bounds for Erdos problem 23')
change('.github/workflows/verify.yml','          python3 results/erdos-23-vega/check_three_colours.py','''          python3 results/erdos-23-vega/check_three_colours.py
          python3 results/erdos-23-vega/check_independence.py
          python3 results/erdos-23-vega/check_large.py''')
change('site/search-aliases.json','"three dominating vertices", "triangle-free Max Cut"','"three dominating vertices", "large independent set", "independent mass", "triangle-free Max Cut"')
change(d/'README.md','The sharp weighted','The weighted')
change(d/'README.md','## Vega templates',r'''## A large independent set

The deletion bound holds whenever an independent set carries at least half the weight. This includes every ordinary triangle-free graph with a vertex adjacent to at least half the vertices. No colouring of the remaining graph is required.

A separate result concerns the weights that maximize the minimum loss on a fixed graph. If that maximum exceeds the conjectured bound, every independent set has strictly less than 47 percent of the mass **at those weights**. The two proofs use exact five-draw certificates and have author checks only.

- [Half-weight theorem](LARGE-INDEPENDENT-SET.md), [verifier](check_large.py) and [data](large_independent_set.json)
- [Cap at maximizing weights](INDEPENDENCE.md), [shared enumeration and verifier](check_independence.py) and [data](independence.json)
- [Sources and audit](INDEPENDENCE-AUDIT.md)

## Vega templates''')

