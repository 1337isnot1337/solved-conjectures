from pathlib import Path
import os, subprocess, re
from scripts.check_lean_docs import ROOT, check_document, repair_document
t=Path(os.environ["P"])
r=Path(os.environ["D"])/"s1655"
(t/"square.md").write_text((r/"square-final.md").read_text())
(t/"square.py").write_bytes((r/"square.py").read_bytes())
p=t/"README.md"; s=p.read_text()
assert s.count("2n/5-O(1)")==1
s=s.replace("2n/5-O(1)","4n/9-O(1)")
a=s.index("The [rounded lower bound]")
b=s.index("These bounds",a)
s=s[:a]+r"""The [square-metric argument](square.md) raises the lower coefficient
from $`2/5`$ to $`4/9`$. Any sequence approaching $`4/9`$ has
asymptotically equal numbers of positions on all nine edges of
a triangular bipyramid. [Finite checks](square.py).
The proof uses an integral obstruction on fourteen positions from
the [earlier rounded bound](exact-lower.md).

"""+s[b:]
a=s.index("have degree above three.")
b=s.index("For [half-integral",a)
s=s[:a]+"""have degree above three. The square argument removes that restriction.

"""+s[b:]
p.write_text(s)
for p in [t/'square.md',t/'README.md']:
 s=repair_document(p.read_text())
 p.write_text(s)
 assert not list(check_document(ROOT,p.resolve(),s)),list(check_document(ROOT,p.resolve(),s))[:6]
 forms=re.findall(r'\$\x60([^\x60]*)\x60\$',s)+re.findall('\x60\x60\x60math\\n([^'+chr(96)+']+)\x60\x60\x60',s)
 a=subprocess.run(['pandoc','--mathml','-f','markdown','-t','html5'],text=True,input='\n\n'.join('$$'+v+'$$' for v in forms),capture_output=True,check=True)
 print(p.name,len(forms),a.stdout.count('<math'),a.stderr[:660])
 assert not a.stderr
