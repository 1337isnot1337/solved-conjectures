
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

