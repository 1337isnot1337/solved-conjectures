from pathlib import Path
import os
from scripts.check_lean_docs import ROOT,check_document,repair_document
source=Path(os.environ['D'])/'apn'/'packet'
sub=Path(os.environ['T'])
prefix=sub.parts[0]
for f in source.iterdir():
 p=sub/f.name
 s=f.read_text().replace(r'c\, 2^m\sqrt{\frac{m}{\log(2m)}}',r'c\,m2^m')
 s=s.replace('[studio-quire]','[Rowen at Studio Quire]')
 if prefix=='research':
  s=s.replace('/tree/main/results/quadratic-apn-mask-bound','/tree/research/research/quadratic-apn-mask-bound')
 if f.name=='check.py':
  s=s.replace('checks = closed = 0','checks = closed = edges = 0')
  s=s.replace('                if commute:\n', '''                if commute and rank(add(u, w)) == 4:
                    # An edge with invertible difference separates every
                    # nonzero vector in the first block, as in (5).
                    edges += 1
                    other = compose(w, w)
                    for x in range(1, 16):
                        if not action(p, x):
                            assert action(diag, x) != action(other, x)
                if commute:
''')
  s=s.replace('    assert 0 < closed < checks','    assert 0 < closed < checks and edges > 0')
  s=s.replace('closed shifts:", checks, closed)', 'closed shifts, ordered edges:",\n          checks, closed, edges)')
 if p.suffix=='.md':
  s=repair_document(s).replace("\n\n\n","\n\n")
  p.write_text(s)
  assert not list(check_document(ROOT,ROOT/p,s)),list(check_document(ROOT,ROOT/p,s))[:3]
 else:p.write_text(s)
if prefix=='results':
 for q in ('README.md','CONTENTS.md'):
  p=Path(q)
  s=p.read_text().replace(r'c\,2^m\sqrt{m/\log(2m)}',r'c\,m2^m')
  assert s.count(r'c\,m2^m')>=1
  p.write_text(s)
