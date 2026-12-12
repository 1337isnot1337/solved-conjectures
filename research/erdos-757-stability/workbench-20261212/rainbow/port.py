from pathlib import Path
import os, subprocess
from scripts.check_readme_verification import parse_results
d=Path("results/erdos-810-typical-latin")
home=Path(os.environ["D"])
research="f462139738907586e623a69df6da313126a5c796"
def port(f):
 return subprocess.check_output(["git","show",research+":research/erdos-burr-graham-sos-rainbow-four-cycle/"+f],text=True)
def change(p,old,new):
 p=Path(p)
 t=p.read_text()
 assert t.count(old)==1,(p,old)
 p.write_text(t.replace(old,new))
f=d/"COMMUTATION.md"
f.write_text(port(f.name).replace("](ARBITRARY-GROUPS.md)","](https://github.com/1337isnot1337/solved-conjectures/blob/"+research+"/research/erdos-burr-graham-sos-rainbow-four-cycle/ARBITRARY-GROUPS.md)"))
change(f,"The [12 December source screen]", """[Gyárfás, Sárközy and Wagner](https://doi.org/10.1016/j.disc.2026.115005) already rule out positive density for shifted and translation invariant perfect colorings. In the perfect setting each color matrix is a permutation. Exact commutation with the transpose of the adjacency matrix then says that the permutation preserves adjacency after identification. We claim no priority for excluding translation invariant perfect examples. Our disagreement bound allows incomplete matchings and counts the errors for **every** identification. The template statements also allow real weights and repeated pairs. The comparison uses the published abstract. I could not check the authors' full definition of translation invariance in the article. [Hu, Kong and Wang](https://arxiv.org/abs/2609.02845) bound the number of colors in terms of degeneracy and degree, a different question.

The [12 December source screen]""")
(d/"check_commutation.py").write_text(port("check_commutation.py"))
change(d/'README.md',"- The [source comparison, scope and checks]", """- The [matrix obstruction](COMMUTATION.md) shows how far any dense proper example has to be from a coloring whose color matrices commute with the transpose of its adjacency matrix. It also gives the sharp exponent five for templates satisfying the commutation hypothesis.
- The [source comparison, scope and checks]""")
with (d/"README.md").open("a") as fp:
 fp.write("""
<details>
<summary>Citation</summary>

If you use these results, please credit the authors and cite [Cinna Davis](https://itsdavis.com/) and the specific source you used, such as the [exponent theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-810-typical-latin/LATIN-EXPONENT.md) or the [matrix obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-810-typical-latin/COMMUTATION.md). Please credit [prior work](RANDOM-LATIN-AUDIT.md) separately. When author context helps, link Cinna Davis’s [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles.

</details>
""")
change("README.md","Erdős 810 remains open for arbitrary colorings.","A matrix bound restricts dense examples. Erdős 810 remains open for arbitrary colorings.")
change("CONTENTS.md","A selection can depend on the entire square. The arbitrary-coloring case is open.","A selection can depend on the entire square. A [matrix obstruction](results/erdos-810-typical-latin/COMMUTATION.md) applies to every proposed dense proper example. The arbitrary-coloring case is open.")
change("HISTORY.md","It also gives a bounded-pair criterion for the original question.","It also gives a bounded-pair criterion for the original question. A [supplement](results/erdos-810-typical-latin/COMMUTATION.md) bounds the number of matrix disagreements in dense proper examples and proves the sharp fifth-power inequality for commuting templates.")
change("docs/lean-status.md","for Erdős 810, with finite counting checks and an author audit.","and [matrix obstruction](../results/erdos-810-typical-latin/COMMUTATION.md) for Erdős 810, with finite checks and an author audit.")
for p,indent in [('docs/verification.md',''),('.github/workflows/verify.yml','          ')]:
 cmd=indent+"python3 -I -B results/erdos-810-typical-latin/check_latin_exponent.py"
 change(p,cmd,cmd+"\n"+indent+"python3 -I -O -B results/erdos-810-typical-latin/check_commutation.py")
change("docs/verification.md","ordered patterns of triples. The [proofs]","ordered patterns of triples. The [matrix check](../results/erdos-810-typical-latin/COMMUTATION.md#scope-and-checks) compares the trace and operator estimates on 4,096 templates and tests all identifications on one small cyclic example. The [proofs]")
assert parse_results(Path('README.md').read_text())==parse_results(subprocess.check_output(['git','show','origin/main:README.md'],text=True))
print("Ranked pairs match main")
