import os,shutil,sys
from pathlib import Path
sys.path.insert(0,'scripts')
from check_readme_verification import parse_results
src=Path(os.environ['W'])/'repo/research/erdos-triangle-free-bipartization'
res=Path('results/erdos-23-vega')
shutil.copyfile(src/'DOMINATION-THREE.md',res/'DOMINATION-THREE.md')
def replace(path,a,b):
    p=Path(path)
    t=p.read_text()
    assert t.count(a)==1,(path,a)
    p.write_text(t.replace(a,b))
prior=parse_results(Path('README.md').read_text())
replace('README.md','graph](results/erdos-23-vega/THREE-COLOURS.md) and for [all four Vega families and their homomorphic preimages](results/erdos-23-vega/PROOF.md).','graph](results/erdos-23-vega/THREE-COLOURS.md), every triangle-free graph with [domination number at most three](results/erdos-23-vega/DOMINATION-THREE.md) and [all four Vega families](results/erdos-23-vega/PROOF.md), including their homomorphic preimages.')
assert prior==parse_results(Path('README.md').read_text())
print(len(prior),'ranked entries unchanged')
replace('CONTENTS.md','and no independent review. The [independently reviewed Vega proof]', 'and extends to all triangle-free graphs with [domination number at most three](results/erdos-23-vega/DOMINATION-THREE.md) and their homomorphic preimages. Both additions have author checks only. The [independently reviewed Vega proof]')
for f in ('docs/lean-status.md','docs/verification.md'):
    replace(f,'(three-colour and Vega partial theorems)','(three-colour, domination and Vega partial theorems)')
replace('docs/lean-status.md','uses an exact computer-assisted proof with author checks.','uses an exact computer-assisted proof. Its [domination extension](../results/erdos-23-vega/DOMINATION-THREE.md) uses that theorem and three link inequalities. Both have author checks only.')
replace('docs/verification.md','For the Vega theorem, read','The [domination theorem](../results/erdos-23-vega/DOMINATION-THREE.md) uses the three-colour theorem. Check the five cuts and the weighted sum of the link inequalities in (3). No further computation is required.\n\nFor the Vega theorem, read')
replace('docs/verification.md','Neither result has a Lean formalization.','None of these results has a Lean formalization.')
replace('HISTORY.md','Erdős’s cut bound for all three-colourable triangle-free graphs','Erdős’s cut bound for three colours or three dominating vertices')
replace('HISTORY.md','Its [certificate and checks](results/erdos-23-vega/THREE-COLOUR-AUDIT.md) supplement the earlier Vega result.','Its [certificate and checks](results/erdos-23-vega/THREE-COLOUR-AUDIT.md) also support the [domination extension](results/erdos-23-vega/DOMINATION-THREE.md), which includes four-chromatic graphs. Both supplement the earlier Vega result.')
replace('site/search-aliases.json','"tripartite", "triangle-free Max Cut"','"tripartite", "domination number three", "three dominating vertices", "triangle-free Max Cut"')
replace(res/'README.md','Neither result is counted','None of these results is counted')
replace(res/'README.md','## Vega templates','''## Three dominating vertices

A triangle-free graph with a dominating set of size at most three also satisfies the sharp bound, as does every homomorphic preimage. This includes four-chromatic graphs. The proof applies the three-colour result to a subgraph and uses three link inequalities to control the remaining edges. It has author checks only.

- [Proof and checks of the domination theorem](DOMINATION-THREE.md)

## Vega templates''')
replace(res/'THREE-COLOUR-AUDIT.md','Three-colour theorem — source and verification record','Three colours and three dominating vertices — sources and verification')
replace(res/'THREE-COLOUR-AUDIT.md','The proof imports [Balogh,','''The [domination theorem](DOMINATION-THREE.md) extends the bound to every triangle-free graph with at most three dominating vertices in a dominating set, and to all its homomorphic preimages. The [earlier degree-three reduction](https://github.com/1337isnot1337/solved-conjectures/blob/233024dd5f8f5ea685c682c736230a87372614a8/research/erdos-triangle-free-bipartization/DEGREE-THREE-ROOT.md) left a tripartite core. The new link inequalities and their weighted sum resolve that case, including independent dominating triples with no common neighbour. The proof records the author checks. Neither new theorem has had independent review.

The three-colour proof imports [Balogh,'''.replace('with at most three dominating vertices in a dominating set','with domination number at most three'))
