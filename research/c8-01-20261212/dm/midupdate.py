from pathlib import Path
import os,subprocess
def replace(file,old,new):
 p=Path(file);s=p.read_text()
 assert s.count(old)==1,(file,old)
 p.write_text(s.replace(old,new))
def git(*args):return subprocess.check_output(['git',*args])
ref=(Path(os.environ['campaign'])/'dm/research-sha').read_text().strip()
assert git('show',ref+':research/2026-11-21-special-functions-domb/MIDDLE.md')
root=Path('results/sokal-domb')
(root/'README.md').write_text((Path(os.environ['campaign'])/'dm/midlanding.md').read_text().replace('MIDREF',ref))
for name in ['BULK.md','MIDDLE.md','LOW.md','SWEEP.md']:
 (root/name).write_bytes(git('show',ref+':research/2026-11-21-special-functions-domb/'+name))
replace('README.md','In arbitrary shifted Hankel minors of large degree, every coefficient is positive outside any fixed relative neighborhood of the top, with a neighborhood of the midpoint also excluded for Domb.',r'For every fixed $`\epsilon\gt0`$, all shifted Hankel minors of sufficiently large degree $N$ have strictly positive coefficients through $`(1-\epsilon)N`$, without restrictions on the order or index gaps.')
replace('CONTENTS.md','from the constant term up to any fixed proportion below the top, with a relative neighborhood of the midpoint also excluded for Domb.', 'from the constant term up to any fixed proportion below the top in both shifted families.')
replace('CONTENTS.md','[Low coefficients](results/sokal-domb/LOW.md)','[Low coefficients](results/sokal-domb/LOW.md) · [Domb midpoint](results/sokal-domb/MIDDLE.md)')
replace('docs/verification.md','[density calculations](../results/sokal-domb/DENSITY.md).', '[density calculations](../results/sokal-domb/DENSITY.md). The [Domb midpoint](../results/sokal-domb/MIDDLE.md) needs the [short-segment lemma](../results/sokal-domb/SWEEP.md).')
replace('docs/verification.md','their shifts and five rational bounds.', 'their shifts and six rational bounds.')
replace(root/'check.py','    checks = [','''    def inverse(p, a):
        return 1 / ((p-a)*(1-p))

    c1 = inverse(Q(1, 9), Q(1, 64))
    c3 = inverse(Q(4, 9), Q(1, 5))
    checks = [
        (5*c1 + 4*c3)/1296 == Q(3, 44) < Q(3, 32),''')
replace(root/'check.py','and five rational bounds', 'and six rational bounds')
