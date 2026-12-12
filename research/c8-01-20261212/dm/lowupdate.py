from pathlib import Path
import os,subprocess
def replace(file,old,new):
 p=Path(file);s=p.read_text()
 assert s.count(old)==1,(file,old)
 p.write_text(s.replace(old,new))
def git(*args):return subprocess.check_output(['git',*args])
ref=(Path(os.environ['campaign'])/'dm/research-sha').read_text().strip()
assert git('show',ref+':research/2026-11-21-special-functions-domb/LOW.md')
root=Path('results/sokal-domb')
(root/'README.md').write_text((Path(os.environ['campaign'])/'dm/lowlanding.md').read_text().replace('LOWREF',ref))
for name in ['LOW.md','DENSITY.md']:
 (root/name).write_bytes(git('show',ref+':research/2026-11-21-special-functions-domb/'+name))
replace('README.md','For both shifted sequences, the proportion of strictly positive coefficients tends to one uniformly over all Hankel minors as the sum of their indices grows.','In arbitrary shifted Hankel minors of large degree, every coefficient is positive outside any fixed relative neighborhood of the top, with a neighborhood of the midpoint also excluded for Domb.')
replace('CONTENTS.md','away from both ends of the coefficient range, with the midpoint also excluded for Domb.','from the constant term up to any fixed proportion below the top, with a relative neighborhood of the midpoint also excluded for Domb.')
replace('CONTENTS.md','[Proof](results/sokal-domb/BULK.md)','[Interior proof](results/sokal-domb/BULK.md) · [Low coefficients](results/sokal-domb/LOW.md)')
replace('docs/lean-status.md','[Interior coefficients of arbitrary Hankel minors](../results/sokal-domb/)', '[Low and interior coefficients of arbitrary Hankel minors](../results/sokal-domb/)')
replace('docs/verification.md','with its [contour estimates](../results/sokal-domb/CUTS.md).','with its [contour estimates](../results/sokal-domb/CUTS.md), then the [low coefficients](../results/sokal-domb/LOW.md) and [density calculations](../results/sokal-domb/DENSITY.md).')
replace('HISTORY.md','Interior coefficients for two Domb families','Low and interior coefficients for two Domb families')
replace(root/'BULK.md','The theorem leaves the two end ranges, the middle transition for Domb and possible finite exceptions open.', 'The [low-coefficient theorem](LOW.md) covers the lower end. The upper end, the middle transition for Domb and possible finite exceptions remain open.')
