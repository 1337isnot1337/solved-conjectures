from pathlib import Path
import os
p=Path(os.environ['f'])
d=Path(__file__).parent
s=(d/'main.txt').read_text()+'\n'+(d/'checks.txt').read_text()
(d/'seven.md').write_text(s)
s=(d/'seven-tail.md').read_text()
a=s.index('If no point is distinguished, take a')
b=s.index('With a distinguished point put',a)
s=s[:a]+(d/'terminal.txt').read_text()+'\n'+s[b:]
s=s.replace('or the two-position fact on five, respectively,','or the two-position fact on five for zero failures,')
(d/'seven-tail.md').write_text(s)
s=(p/'middle_check.py').read_text()
s=s.replace("    b = 3 if N <= 10 else 4","    b = 2 if N == 7 else (3 if N <= 10 else 4)")
s=s.replace("    rates = ([0, 0]", "    p = Q(1, 7) if N == 7 else Q(1, 6)\n    rates = ([0, 0]").replace("+[Q(1, 6)]+[0]*(b-1)","+[p]+[0]*(b-1)").replace("[Q(1, 6)-U+delta-s]","[Q(1, 3)-p-U+delta-s]")
s=s.replace('    unit = base*w(V)','    unit = lcm(7, base)*w(V)').replace('return base*(w(A+x)-w(A))','return lcm(7, base)*(w(A+x)-w(A))')
s=s.replace("P, D = int(unit*(U+Q(1, 6))), int(unit*(U+Q(1, 3)))","P = int(unit*(U+Q(1, 6)))\n        D = int(unit*(U+p+Q(1, 6)))\n        J = int(unit*(U+p))")
s=s.replace('if any(3*cost(x, A) > unit for x in left):','if any(cost(x, A) > (Q(1, 2)-p)*unit for x in left):').replace('            for z in Z:', '            if len(must) > b:\n                continue\n            for z in Z:')
s=s.replace('<= P+s*unit*(y == u)', '<= J+s*unit*(y == u and N != 7)')
s=s.replace('for q in range(9, 15):','for q in range(8, 15):').replace('        if q >= 10:\n            values +=','        if q >= 9:\n            values +=')
(d/'middle_check.py').write_text(s)
