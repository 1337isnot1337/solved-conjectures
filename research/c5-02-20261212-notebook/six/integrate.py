from pathlib import Path
import subprocess,sys,os,json,shutil
sys.path.insert(0,"scripts")
from check_readme_verification import parse_results
from check_lean_docs import check_document, ROOT,repair_document
base="7fc643ae8"
s="shifted-lonely-runner-counterexamples"
p=Path("results")/s
w=Path(os.environ["W"])
q=w/"repo/research/shifted-lonely-runner"
def get(ref,fn):
 return subprocess.check_output(["git","show",ref+":"+str(fn)],text=True)
for name in ["SIX.md","SIX-AUDIT.md","check_six.cpp","check_six_small.py"]:
 shutil.copyfile(q/name,p/name)
def sub(path,a,b):
 path=Path(path)
 data=path.read_text()
 assert data.count(a)==1,(path,a)
 path.write_text(data.replace(a,b))
file=Path("HISTORY.md")
h=file.read_text()
i=h.index("## 12 December 2026 — Shifted lonely runner minimizers")
j=h.index("\n## ",i+1)+1
assert h[:i]+h[j:]==get(base,"HISTORY.md")
file.write_text(h[:i]+h[j:])
block=h[i:j].replace('(results/', '(../results/')
daily='docs/history-2026-12-12.md'
target='## 12 December 2026 — Divisibility in automatic relations'
sub(daily,target,block+target)
sub(daily,'The [six-speed contact argument](../results/'+s+'/SIX-PHASES.md) gives every optimal shift for their example of value $2/15$.','The [six-speed classification](../results/'+s+'/SIX.md) proves their list of 23 counterexamples complete and gives the unique normalized minimizer $(2,3,4,5,6,8)$, with value $2/15$. A [contact argument](../results/'+s+'/SIX-PHASES.md) determines all optimal shifts.')
sub(daily,'The new witnesses have exact checks without independent review or Lean.','The classifications use exact integer calculations. The new results have no independent mathematical review or Lean verification.')
sub('README.md','We also classify the [all optimal shifts](results/'+s+'/SIX-PHASES.md) for $(2,3,4,5,6,8)$.','At [six speeds](results/'+s+'/SIX.md) the 23 counterexamples of Blanco, Criado and Santos form the complete normalized list. Only $(2,3,4,5,6,8)$ attains $2/15$ among these normalized tuples.')
sub('CONTENTS.md','The [six-speed shift theorem](results/'+s+'/SIX-PHASES.md) describes every optimal shift at $(2,3,4,5,6,8)$.','The [six-speed classification](results/'+s+'/SIX.md) gives exactly 23 normalized counterexamples and 21 equality cases. The unique normalized minimizer is $(2,3,4,5,6,8)$. Its [optimal shifts](results/'+s+'/SIX-PHASES.md) are parametrized by a segment times a triangle.')
sub('CONTENTS.md','classifies all exceptions to the bound $1/6$.','classifies all exceptions to the bound $1/6$. The [six-speed proof](results/'+s+'/SIX.md) establishes $`\Gamma(6)=2/15`$ and proves the completeness suggested after Proposition 5.13 of [Blanco, Criado and Santos](https://arxiv.org/abs/2603.24784v4). [Checks and dependencies](results/'+s+'/SIX-AUDIT.md).')
sub('site/search-aliases.json','"six speeds 2/15 optimal shifts"','"six speeds 2/15 optimal shifts",\n    "Blanco Criado Santos 23 six-speed counterexamples"')
sub(p/"README.md","[Six-speed shifts](SIX-PHASES.md)","[Six speeds](SIX.md) · [Six-speed shifts](SIX-PHASES.md)")
sub(p/"README.md","At [five speeds](FIVE.md) we obtain the complete classification, including all optimal shifts.","At [five speeds](FIVE.md) and [six speeds](SIX.md) we obtain complete classifications, including all optimal shifts.")
sub(p/"README.md","completed the five-speed case using the earlier work of Blanco, Criado and Santos, classified the shifts at their six-speed example,","completed the five- and six-speed cases using the earlier work of Blanco, Criado and Santos,")
sub(p/"README.md","**Optimal shifts at $(2,3,4,5,6,8)$.** Blanco, Criado and Santos proved that the minimum for this tuple is $2/15$.","**The six-speed classification.** Blanco, Criado and Santos gave 23 counterexamples and 21 equality cases through speed sum 90. The [new proof](SIX.md) shows that the lists are complete up to order and common scaling. The tuple $(2,3,4,5,6,8)$ alone minimizes the value after normalization. Its value $2/15$ was proved by Blanco, Criado and Santos. [Attribution and checks](SIX-AUDIT.md).\n\n**Optimal shifts at $(2,3,4,5,6,8)$.**")
sub(p/"README.md","The five-speed theorem uses an [integer calculation](check_five.cpp).","The classifications use [integer calculations at five speeds](check_five.cpp), a [small-case test at six speeds](check_six_small.py) and the [six-speed tail verifier](check_six.cpp).")
sub("docs/verification.md","The [six-speed shift proof]","The [six-speed classification](../results/"+s+"/SIX.md) combines the published counts through sum 90 with a small-case check and a lattice enumeration. The [six-speed audit](../results/"+s+"/SIX-AUDIT.md) gives the expected output. The [six-speed shift proof]")
cmds=['python3 -I -O -B results/'+s+'/check_six_small.py','g++ -std=c++20 -O3 -Wall -Wextra -Werror results/'+s+'/check_six.cpp -o /tmp/shifted-six','/tmp/shifted-six']
for path in [p/"README.md","docs/verification.md"]:
 sub(path,'\n/tmp/shifted-five\n','\n/tmp/shifted-five\n'+'\n'.join(cmds)+'\n')
yml='.github/workflows/verify.yml'
line='      - name: Verify shifted lonely runner covers at 81 and 84'
sub(yml,line,'      - name: Verify the six-speed shifted lonely runner classification\n        run: |\n'+''.join('          '+row.replace('/tmp/shifted-six','"$RUNNER_TEMP/shifted-six"')+'\n' for row in cmds)+line)
old=get(base,'README.md')
new=Path('README.md').read_text()
assert parse_results(old)==parse_results(new)
def drop(s):
 return [x for x in s.splitlines() if not x.startswith("- [Shifted Lonely Runner]")]
assert drop(old)==drop(new)
print('Preserved base ranks',len(parse_results(new)))
for fn in ['README.md','CONTENTS.md',daily,'docs/verification.md',p/'README.md',p/'SIX.md',p/'SIX-AUDIT.md']:
 path=Path(fn)
 err=list(check_document(ROOT,path,path.read_text()))
 print(fn,len(err),err[:2])
 assert not err
json.loads(Path('site/search-aliases.json').read_text())

