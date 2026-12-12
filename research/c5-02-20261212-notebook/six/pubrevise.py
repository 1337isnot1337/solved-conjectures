import sys,re
from pathlib import Path
base=Path(sys.argv[1])
def replace(s,old,new):
 assert s.count(old)==1, (old,s.count(old))
 return s.replace(old,new)
def save(p,s):
 assert 'FIVE.md' not in s and 'FIVE-AUDIT.md' not in s and 'check_five' not in s,p
 p.write_text(s)
for f in ['FIVE.md','FIVE-AUDIT.md','check_five.cpp']:
 (base/f).unlink()
p=base/'MINIMIZERS.md'
s=replace(p.read_text(),'A [separate calculation and contact argument](FIVE.md) identify the exact tuple and all optimal shifts.',r'The full classification at five speeds was already known. See [Aoireumhal’s five-speed theorem](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/proof.en.md) and the [source record](MINIMIZER-AUDIT.md).')
save(p,s)
p=base/'MINIMIZER-AUDIT.md'
s=replace(p.read_text(),'The [five-speed classification](FIVE.md) uses a separate, faster argument. ','')
pos=s.index('* [Malikiosis, Santos and Schymura')
s=s[:pos]+r"""* [Aoireumhal’s proof](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/proof.en.md) establishes the sharp global bound $15/94$ and the $1/6$ bound off the exceptional ray. The [spectrum supplement](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/spectrum.en.md) also classifies the five-speed equality cases. The [spectrum archive](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/spectrum-replay.zip) contains the full description of the optimal phases in `spectrum/canonical/extremal-rigidity.tex`. See the [priority correction](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7657316623). We claim no five-speed discovery. These sources deal with the first six values for five speeds. The classification in this package concerns six speeds.
* [Aoireumhal, Derived Sets of Shifted Lonely Runner Spectra](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/shifted-spectrum-topology.pdf), 2 December 2026, proves the compactness and ordinal structure of the shifted spectrum. In particular, an admissible limit torus eventually contains its approximants. The paper treats strict approximation of a product with a free circle, and Theorem 3 gives a reverse inclusion under a general-position assumption. Section 5 explains the role of finite maximizing sets. Here one needs an effective decision for each rational subspace, including cases with positive-dimensional maximizing sets. The cell test in Sections 3–5 handles those cases and gives the finite list of spaces in Section 6. We make no novelty claim for compactness, attainment, rational worst phases or the topology results.
"""+s[pos:]
save(p,s)
p=base/'SIX-AUDIT.md'
s=replace(p.read_text(),'The [five-speed screen](FIVE-AUDIT.md) and [general minimizer screen](MINIMIZER-AUDIT.md) give','The [general minimizer screen](MINIMIZER-AUDIT.md) gives')
pos=s.index('The [general minimizer screen]')
s=s[:pos]+r"""[Aoireumhal’s proof](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/proof.en.md) establishes the sharp global bound $15/94$ and the $1/6$ bound off the exceptional ray. The [spectrum supplement](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/spectrum.en.md) also classifies the five-speed equality cases. The [spectrum archive](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/spectrum-replay.zip) contains the full description of the optimal phases in `spectrum/canonical/extremal-rigidity.tex`. See the [priority correction](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7657316623). We claim no five-speed discovery. These sources deal with the first six values for five speeds. The classification in this package concerns six speeds.

The two filters in Section 5 of the six-speed proof use only the two lower bounds above. The earlier proof is computer assisted. I read the statement, argument, [verification record](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/VERIFICATION.md) and supporting material at `973f2f117569bfc53efcd0c5332ed3f671a74577`. I did not run its formal verification or audit its computational atlas. The cover of the exceptional tuple and its exact value are also in Proposition 5.11 of Blanco, Criado and Santos. The [spectrum topology paper](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/shifted-spectrum-topology.pdf) addresses limits of values and does not give a list at six speeds.

"""+s[pos:]
save(p,s)
p=base/'SIX-PHASES.md'
s=replace(p.read_text(),'As in the [five-speed contact argument](FIVE.md), choose','At a covering, choose')
s=replace(s,'[Five-speed proof](FIVE.md)','[Six-speed classification](SIX.md)')
s=replace(s,'Draw $i\\to j$ for a chosen continuation that starts exactly at the endpoint.',r'Such a continuation exists because there are only finitely many intervals in a period. Conversely, these continuations suffice for coverage since an uncovered gap must start at a right endpoint. Draw $i\to j$ for a chosen continuation that starts exactly at the endpoint.')
save(p,s)
p=base/'SIX.md'
s=replace(p.read_text(),'We describe the changes from the [five-speed argument](FIVE.md), including the two geometric estimates that make six speeds tractable. ','')
s=replace(s,'As in the five-speed proof, put','Put')
s=replace(s,'Reduce each row by earlier rows in reverse order. As proved in [Section 1 of the five-speed argument](FIVE.md#1-why-an-infinite-search-reduces-to-four-levels),',r"""For each $h_j$, successively subtract multiples of $h_i$ for $i=j-1,\ldots,1$ so as to round its coefficient on $b_i$ to within $1/2$ of zero. This leaves the larger-index coefficients unchanged by orthogonality. The projected lattice at each step is discrete because projection onto a rational subspace has a rational matrix. A shortest nonzero projected vector extends to a basis by primitivity, and lifting that basis extends the previous rows. Size reduction gives""")
s=replace(s,'### A joint correction of the last two equations',r"""Indeed the projection of $h_{i+1}$ onto $S_{i-1}$ is nonzero and has squared length at least $q_i$ by minimality, whereas the decomposition along $b_i,b_{i+1}$ bounds it by $q_i/4+q_{i+1}$. The final bound follows by summing the squared lengths of the orthogonal components.

### A joint correction of the last two equations""")
s=replace(s,'As in the [five-speed proof](FIVE.md#2-a-finite-covering-certificate-for-a-prefix), these inequalities','These inequalities')
s=replace(s,'These are the projection identities proved for five speeds.',r"""Indeed $D_{r+1}=D_r\|\Pi_r h\|_2^2$. Subtracting the orthogonal projection onto the line spanned by $u$ from $\Pi_r$ gives $\Pi_{r+1}$. Since $u^{\mathsf T}u=D_rD_{r+1}$, multiplying through gives the stated recurrence. All the $P_r$ are integral by the adjugate formula applied to the Gram matrix of $H_r$.""")
s=replace(s,'Two filters follow from the [five-speed theorem](FIVE.md).',r"""We use [Aoireumhal’s five-speed theorem](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/proof.en.md) as an external dependency. For any five distinct positive integer speeds and any shifts, a time exists with all distances at least $15/94$. The bound improves to $1/6$ unless the tuple is a multiple of $(1,2,3,4,5)$ up to permutation. Two filters follow.""")
save(p,s)

def cutline(s,start):
 return '\n'.join(line for line in s.split('\n') if not line.startswith(start))
def nofive(s):
 return '\n'.join(line for line in s.split('\n') if 'shifted-five' not in line)
p=base/'README.md'
s=replace(p.read_text(),'[Five speeds](FIVE.md) · ','')
s=replace(s,'At [five speeds](FIVE.md) and [six speeds](SIX.md) we obtain complete classifications,','At [six speeds](SIX.md) we obtain a complete classification,')
s=replace(s,'completed the five- and six-speed cases using the earlier work of Blanco, Criado and Santos','completed the six-speed classification using the earlier work of Blanco, Criado and Santos and of Aoireumhal')
s,n=re.subn(r'^\*\*The five-speed classification\.\*\* .*\n\n','',s,flags=re.M)
assert n==1
s=replace(s,'The [new proof](SIX.md) shows that the lists are complete up to order and common scaling.','The [new proof](SIX.md) uses [Aoireumhal’s five-speed theorem](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/proof.en.md) and shows that the lists are complete up to order and common scaling.')
s=replace(s,'The classifications use [integer calculations at five speeds](check_five.cpp), a [small-case test at six speeds](check_six_small.py)','The six-speed classification uses a [small-case test](check_six_small.py)')
save(p,nofive(s))
p=base/'PROOF.md'
s=replace(p.read_text(),'[five-speed classification](FIVE.md)','[six-speed classification](SIX.md)')
save(p,s)
p=Path('README.md')
s=replace(p.read_text(),'At [five speeds](results/shifted-lonely-runner-counterexamples/FIVE.md) only multiples and permutations of $(1,2,3,4,5)$ beat $1/6$. ','')
import subprocess
sys.path.insert(0,'scripts')
from check_readme_verification import parse_results
assert parse_results(s)==parse_results(subprocess.check_output(['git','show','HEAD:README.md'],text=True))
save(p,s)
p=Path('CONTENTS.md')
s=replace(p.read_text(),'The [five-speed classification](results/shifted-lonely-runner-counterexamples/FIVE.md) proves uniqueness up to dilation and order, gives all minimizing shifts and completes the equality list of Blanco, Criado and Santos. ','')
s=replace(s,r'The [five-speed proof](results/shifted-lonely-runner-counterexamples/FIVE.md) establishes $`\Gamma(5)=15/94`$ and classifies all exceptions to the bound $1/6$. ','')
save(p,s)
p=Path('docs/history-2026-12-12.md')
s=replace(p.read_text(),'The [five-speed theorem](../results/shifted-lonely-runner-counterexamples/FIVE.md) proves the uniqueness suggested by Blanco, Criado and Santos, excludes further equality cases and classifies the optimal shifts. ','')
s=replace(s,'proves their list of 23 counterexamples complete','proves the list of 23 counterexamples of Blanco, Criado and Santos complete')
s=replace(s,'The classifications use exact integer calculations.','The six-speed proof uses exact integer calculations and cites [Aoireumhal’s five-speed theorem](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/proof.en.md). The [priority check](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7657316623) removed the five-speed claims from this publication.')
save(p,s)
p=Path('docs/verification.md')
s=replace(p.read_text(),' and the [five-speed proof](../results/shifted-lonely-runner-counterexamples/FIVE.md).','.')
s=replace(s,'Reproduce the five-speed tail calculation with a C++20 compiler. The [five-speed audit](../results/shifted-lonely-runner-counterexamples/FIVE-AUDIT.md) gives the expected counts and the dependence on Blanco, Criado and Santos for speed sums through 100.','For the six-speed tail, use a C++20 compiler. Two filters use [Aoireumhal’s five-speed theorem](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/proof.en.md) as an external dependency.')
save(p,nofive(s))
p=Path('.github/workflows/verify.yml')
s=replace(p.read_text(),'Verify shifted lonely runner minimizer examples and the five-speed theorem\n        run: |\n          python3 -I','Verify shifted lonely runner minimizer examples\n        run: python3 -I')
save(p,nofive(s))
p=Path('site/search-aliases.json')
save(p,replace(p.read_text(),'    "Blanco Criado Santos five speeds 15/94",\n',''))
from check_lean_docs import check_document,repair_document,ROOT
for f in subprocess.check_output(['git','diff','--name-only','--diff-filter=AM','HEAD','--','*.md'],text=True).splitlines():
 p=Path(f)
 original=p.read_text()
 fixed=repair_document(original)
 if fixed!=original:print(f,len(fixed)-len(original),'repairs');p.write_text(fixed)
 errors=list(check_document(ROOT,p,fixed))
 print(p,len(errors))
 assert not errors,errors[:3]

