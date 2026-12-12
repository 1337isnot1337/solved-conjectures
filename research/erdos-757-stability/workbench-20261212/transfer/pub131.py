from pathlib import Path
import shutil
import subprocess
from scripts.check_readme_verification import parse_results
from scripts.check_lean_docs import check_document, repair_document

r=Path('results/erdos-757-sidon-subsets')
src=Path('../research/research/erdos-757-stability')
link='https://github.com/1337isnot1337/solved-conjectures/blob/8575482fe0bf838342a7b38c042000f7a18b053a/research/erdos-757-stability/CHAIN.md'

def replace(path, old, new):
    path=Path(path)
    s=path.read_text()
    assert s.count(old)==1,(str(path),old)
    path.write_text(s.replace(old,new))

def before(path,pre,line):
    s=Path(path).read_text()
    old,=[x for x in s.splitlines() if x.startswith(pre)]
    replace(path,old,line)

for name in ('check_forty_two.py','check_prescriptions.py','check_transfer.py'):
    shutil.copyfile(src/name,r/name)
for name in ('FORTY-TWO.md','TRANSFER.md'):
    s=(src/name).read_text().replace('THIRTY-THREE.md','PROOF.md').replace('../erdos-757-transversals/GENERAL.md','GENERAL.md').replace('(CHAIN.md)','('+link+')')
    s=s.replace('**Research proof','**Written proof')
    assert '167,116,257' not in s
    (r/name).write_text(s)
replace(r/'PROOF.md','The [5/9 construction]','For this intermediate estimate the [5/9 construction]')
replace(r/'PROOF.md','The proof includes finite checks.', 'The [transfer argument](TRANSFER.md) improves this lower bound to $131/240$ using a further geometric exclusion. The proof includes finite checks.')
before('README.md', '- [Erdős’s Sidon subset problem]', r'- [Erdős’s Sidon subset problem](results/erdos-757-sidon-subsets/). Every (4,5)-set has a Sidon subset of density at least $131/240$. The sharp constant lies between this bound and $5/9$. [Sidon proof](results/erdos-757-sidon-subsets/TRANSFER.md) · [I11](results/erdos-757-sidon-subsets/PROOF.md) · [Ouahchi’s general transversal inequality](results/erdos-757-sidon-subsets/GENERAL.md)')
replace('CONTENTS.md',r'density at least $6/11$. This increases the universal lower bound by $1/143$.',r'density at least $131/240$. The [transfer proof](results/erdos-757-sidon-subsets/TRANSFER.md) gains $1/2640$ over the [six-elevenths estimate](results/erdos-757-sidon-subsets/PROOF.md).')
replace('docs/lean-status.md','The $6/11$ bound and Ouahchi’s general transversal inequality have written proofs with finite checks. Neither has Lean verification.','The $131/240$ bound, the intermediate I11 estimate and Ouahchi’s general transversal inequality have written proofs with finite checks. None has Lean verification.')
replace('docs/verification.md','yields the density guarantee.','gives $6/11$.')
replace('docs/verification.md','[general theorem](../results/erdos-757-sidon-subsets/GENERAL.md). See','[general theorem](../results/erdos-757-sidon-subsets/GENERAL.md).\n\nFor [the degree-three estimate](../results/erdos-757-sidon-subsets/FORTY-TWO.md) run `python3 results/erdos-757-sidon-subsets/check_prescriptions.py` and `python3 results/erdos-757-sidon-subsets/check_forty_two.py`. For [the transfer to $131/240$](../results/erdos-757-sidon-subsets/TRANSFER.md) run `python3 results/erdos-757-sidon-subsets/check_transfer.py`. See')
replace('HISTORY.md','A 6/11 Sidon subset for Erdős 757','A 131/240 Sidon subset for Erdős 757')
before('HISTORY.md','The [I11 transversal inequality]',r'The [Sidon subset bound](results/erdos-757-sidon-subsets/) for (4,5)-sets improves from the reported $7/13$ to $131/240$. The [I11 proof](results/erdos-757-sidon-subsets/PROOF.md) gives $6/11$. The [transfer](results/erdos-757-sidon-subsets/TRANSFER.md) uses a degree-three estimate and an additional exclusion of Open Problems Lab. The [general result](results/erdos-757-sidon-subsets/GENERAL.md) proves Ouahchi’s proposed transversal inequality without a sparsity assumption. The exact Sidon density remains open. These written proofs use finite checks, without independent review or Lean verification.')
replace('site/search-aliases.json','"transversal inequality", "6/11", "constant 5b"','"transversal inequality", "6/11", "131/240", "23/42", "Q8", "constant 5b"')
q='          python3 results/erdos-757-sidon-subsets/'
replace('.github/workflows/verify.yml',q+'check_general.py','\n'.join(q+'check_'+v+'.py' for v in ['general','prescriptions','forty_two','transfer']))

f=r/'README.md'
replace(f,'$6N/11$ points', '$131N/240$ points')
before(f,'The gain over [Rahim',r'The [self-similar construction](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed) gives an upper bound of $5/9$, leaving a gap of $7/720$. The sharp value in [Erdős Problem 757](https://www.erdosproblems.com/757) remains open.')
replace(f,'The proof establishes','Our [first proof](PROOF.md) establishes')
replace(f,'If the progression system has $c$ components containing an edge, the size guarantee improves to $(6N+4c)/11$.',r'''The resulting $6/11$ improves [Rahim Iqbal’s reported 7/13](https://github.com/teorth/optimizationproblems/pull/706) by $1/143$.

The [degree-three estimate](FORTY-TWO.md) yields $23N/42$ if no point is in more than three progressions. The [transfer to unrestricted degree](TRANSFER.md) uses the eight-point exclusion of Open Problems Lab and gives $(131N+79c)/240$, where $c$ counts components containing edges. The gain in the uniform coefficient over $6/11$ is $1/2640$.''')
replace(f,'- [Sparse transversal theorem', '- [Main Sidon bound](TRANSFER.md) and [degree-three estimate](FORTY-TWO.md)\n- [Sparse transversal theorem')
replace(f,'Both proofs use finite case checks and have had author checks only. There has been no independent review. There is no Lean formalization of either result.', 'The proofs use finite case checks. There has been author checking only, with no independent review or Lean verification.')
replace(f,'and the [general]', 'and the [Sidon bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/TRANSFER.md), [general]')

f=r/'SOURCES.md'
sup=(src/'SOURCES.md').read_text().split('## Degree-three estimate and unrestricted transfer')[-1]
assert 'A-prime' in sup
f.write_text(f.read_text().strip()+'\n\n## Degree-three estimate and unrestricted transfer'+sup)
f=r/'REVIEW.md'
replace(f,'# Verification of the six-elevenths bound','# Verification of the Sidon and transversal bounds')
replace(f,'## Reproduction',r'''## Degree-three and unrestricted steps

The [degree-three induction](FORTY-TWO.md) is for connected critical systems of maximum degree three with a noncubic point. Its finite prescription test propagates guarantees for arbitrary marked contacts, including the repeated leaf in the split-centre join. The last enumeration checks the two possible join levels on 27 points. It is not a size cutoff for the original problem.

The [transfer](TRANSFER.md) works in class Q of Open Problems Lab. Its leaf replacement has changes $(7,6,3)$ in the point, edge and transversal counts and increases the weight by four. This is why a two-contact piece with weight eleven has to be a ten in the proof with two pieces. In the three-piece case where the edge count can tie, the comparison uses fewer high points. The joint deletion uses an inclusion-maximal set of pairwise nonadjacent high points. Its total cost is bounded from above before equality is deduced. The reduction at the last step uses the degree-three classification specifically at deficit two and slack at most three. The upstream certificate for $Q_8$ was checked by matching all 729 middle choices and evaluating the integer identities coefficient by coefficient.

## Reproduction''')
replace(f,'python3 results/erdos-757-sidon-subsets/check_general.py\n', ''.join('python3 results/erdos-757-sidon-subsets/check_'+v+'.py\n' for v in ['general','prescriptions','forty_two','transfer']))
replace(f,'\n\nCounts are labelled',r'''
| [Prescriptions](check_prescriptions.py) | The closure for six ordinary points retains 55, 29 and 56 records at that size in the three types. |
| [Degree-three attachments](check_forty_two.py) | Six four-colour patterns, 721,754 and 36,960 three-link records, and 4,984 final inputs. Of the latter, 416 have four missed ordered choices each. All 1,664 choices fail the structural tests. |
| [Transfer](check_transfer.py) | 914 completions, 76 labelled lists after the two exclusions, and 864 missed choices. Every corresponding two-edge extension creates a forbidden configuration. |

Counts are labelled''')
base=subprocess.check_output(['git','show','origin/main:README.md'], text=True)
assert parse_results(base)==parse_results(Path('README.md').read_text())
changed=subprocess.check_output(['git','diff','--name-only','origin/main','--','*.md'],text=True).splitlines()
for f in set(map(Path,changed))|{r/'FORTY-TWO.md',r/'TRANSFER.md'}:
    s=f.read_text()
    new=repair_document(s)
    if s!=new:
        if f.parent==r:f.write_text(new)
        else:print('Existing file left unchanged by repair',f)
    errors=list(check_document(Path.cwd(),f,f.read_text()))
    assert not errors,errors[:5]
print('Checked',len(changed)+2,'files and unchanged ranks')

