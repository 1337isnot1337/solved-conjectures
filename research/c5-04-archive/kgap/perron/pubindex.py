from pathlib import Path
import subprocess,shutil,sys
base=Path(__file__).parent
r=Path('results/komornik-upper-gaps')
for f in ('conjugates.md','check-conjugates.py'):
    assert not (r/f).exists()
    assert (base/f).read_bytes()==subprocess.check_output(['git','show','4bb1e0d32644696ce8a88b6d33501977bbd897d8:research/komornik-upper-gaps/'+f])
    shutil.copyfile(base/f,r/f)
def change(path,needle,repl):
    p=Path(path)
    s=p.read_text()
    assert s.count(needle)==1,(p,needle)
    p.write_text(s.replace(needle,repl))
def after(path,needle,new):
    change(path,needle,needle+new)
s='Below the golden ratio, every interior point has a universal expansion when the base has no exact binary overlaps.'
change('README.md',s,'Below the golden ratio, every interior point has a universal expansion if there are no exact binary overlaps or if the base has another real conjugate of modulus greater than one.')
after('CONTENTS.md','[every interior point has a universal expansion](results/komornik-upper-gaps/universal-expansions.md).',' Even with exact overlaps, any [exceptional base](results/komornik-upper-gaps/conjugates.md) must be a Perron unit with all other real conjugates strictly inside the unit circle.')
change('docs/lean-status.md','Scaled spectra, upper gaps and universal expansions without exact overlaps.','Scaled spectra, upper gaps and conjugate restrictions for universal expansions.')
after('docs/history-2026-12-12.md','[finite checks](../results/komornik-upper-gaps/check-universal.py) test the branching and counting steps.',"\n\n[Conjugate restrictions](../results/komornik-upper-gaps/conjugates.md) extend the universal-expansion conclusion to all totally real non-Pisot bases in that interval. A base where the conclusion fails must be a Perron unit, with every other real conjugate of modulus less than one. The proof gives a uniform gap between the base and the other conjugate moduli on compact subintervals.")
for f,indent in [('.github/workflows/verify.yml','          '),('docs/verification.md','')]:
    s=indent+'python3 -I -B results/komornik-upper-gaps/check-'
    after(f,s+'universal.py','\n'+s+'conjugates.py')
after('docs/verification.md','[universal expansion theorem](../results/komornik-upper-gaps/universal-expansions.md).',' The fifth checks a degree-12 example with an exact overlap and both digit policies in the [conjugate argument](../results/komornik-upper-gaps/conjugates.md).')
after(r/'README.md','The gap conjecture requires approximation at the original scale.',"\n\n**Conjugate restrictions.** Even when two different words give the same finite sum, [the universal-expansion conclusion](conjugates.md) holds for every totally real non-Pisot base in that interval. Any exceptional base must be a Perron unit whose other real conjugates have modulus strictly below one. The proof gives a uniform bound on the ratio of conjugate moduli to the base on compact subintervals and applies to an explicit degree-12 example.")
change(r/'README.md','and [the translation and branching examples](check-universal.py).','[the translation and branching examples](check-universal.py) and [the conjugate tests](check-conjugates.py).')
with (r/'AUDIT.md').open('a') as f:
    f.write('\n'+(base/'audit.md').read_text())

