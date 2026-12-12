from pathlib import Path
import os
d=Path(os.environ['d'])
s=(d/'intervals.md').read_text().split('### Choosing the exponents and the integers')[0]+(d/'groups.md').read_text()
s=s.replace(' H^8',' H^8').replace('H^8\\lt n\\le H^8+H','H\\lt n\\le H+L')
s=s.replace('Let $`H`$ tend to infinity, $`H\\lt n\\le H+L`$, $`X=2^n`$, $`T=\\log H`$.',r'''Let $`H`$ tend to infinity and put

```math
 T=\log H,\qquad L=\lfloor H e^{-\sqrt T}\rfloor,\qquad
 H\lt n\le H+L,\qquad X=2^n .
```
''')
s=s.replace('1\\le d\\le H','1\\le d\\le L')
s=s.replace('0\\le t\\le T`$. The means','0\\le t\\le\\log L`$. The means').replace('T/K+O(1)','(\\log L)/K+O(1)').replace('put $`y=2^H`$, $`D=','put $`y=2^L`$, $`D=')
s=s.replace(' \\lim_{H\\to\\infty}\\frac{\\log(H/P_E(H))}{f(H)}=a.',r''' \lim_{H\to\infty}\frac{\log(H/P_E(H))}{f(H)}
 =\lim_{H\to\infty}\frac{\log(H/|E\cap[1,H]|)}{f(H)}=a.''')
s=s.replace('The construction below makes the difference visible by placing the densest groups far from the origin.',r'''In the construction below $`h_j=2a+o(1)`$ in that theorem, so its series diverges for every shift. The gap hypothesis cannot simply be dropped from that test.

**Corollary.** For any function $`G`$ on the positive integers with values at least one, the following are equivalent.

* Some single primitive set has at least $`G(H)`$ exponents $`1\le m\le H`$ with $`A(2^m)\ge\delta 2^m`$ for all sufficiently large $`H`$, for some fixed $`\delta>0`$.
* $`\liminf_{H\to\infty}\log(H/G(H))/f(H)>0`$.

Necessity follows from (1) with all qualifying exponents. For sufficiency choose $`a`$ strictly between zero and the lower limit and apply (2). Thus one can characterize all eventual lower bounds on the number of peaks even without specifying their locations.''')
assert 'H^8' not in s and s.count('### Narrow strips')==1 and 'X=2^n .' in s
(d/'translated.md').write_text(s)
