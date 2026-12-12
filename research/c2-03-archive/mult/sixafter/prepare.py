from pathlib import Path
d=Path(__file__).parent
p=d/'six-after.md'
s=p.read_text()
s=s.replace('We prove the [interval theorem](interval.md) in uniformity nine and up to the first transition in uniformity eight. On this part of the argument there are just two blocks of size three after the start. We give an analytic proof.', 'We give an analytic proof of the [interval estimate](interval.md) from the first transition onward in uniformity nine and through the first transition in uniformity eight. The earlier part for nine uses the [seven-position result](seven.md), which includes computer-assisted steps.')
a=s.index('If all outside increments over Z are at most')
b=s.index('Finally suppose there is an increment',a)
s=s[:a]+r"""Suppose all outside increments over Z are at most $`1/3`$. Call a point outside Z low if its increment over Z is at most T. All points outside C are low.

* With two or three low points and $`|C|=7`$, take both points outside C for R. Choose as first point of Y the low point inside C if one exists, and u otherwise. The three other points of $`C\setminus Z`$ all cost above T over Z. Thus the increment at the first point of Y given its complement is below $`1-5T\le1/3+s`$. The last pair satisfies all remaining bounds by closedness.
* With three low points and $`|C|\le6`$, these three are the complement of C. Their increments over C are at most T, and $`w(C)>2T+3T\ge1/2`$ by counting the points in C outside Z.
* With exactly four low points, fix their complement. At most $`1-4T\le1/2`$ remains. Apply the one-position fact at $`1/3`$ to leave three. With five or more low points use the two-position fact on five. Apply the one-position fact on Y at $`1/2`$ after fixing its complement for the terminal pair.

"""+s[b:]
p.write_text(s)
s=(d.parent/'seven'/'middle_check.py').read_text()
s=s.replace('    b = 2 if N == 7 else (3 if N <= 10 else 4)','    b = 2 if N == 7 else (3 if N <= 10 else 4)')
s=s.replace('    assert min(rates)', '    if N == 6:\n        rates = rates[:h]+[Q(1, 6)+delta-s, 0, 0, Q(1, 6), s, 0]\n    assert min(rates)')
s=s.replace('if any(3*cost(x, V-sum(Y)) > unit for x in Y):','if any(cost(x, V-sum(Y)) > (Q(1, 3)+s*(x == u and N == 6))*unit for x in Y):')
s=s.replace('                        other = [x for x in left if x not in must+Y]', '''                        if N == 6:
                            yield first+[x for x in left if x not in Y]+Y
                            continue
                        other = [x for x in left if x not in must+Y]''')
s=s.replace('for q in range(8, 15):','for q in range(7, 15):').replace('        if q >= 9:\n            values +=','        if q >= 8:\n            values +=')
(d/'middle_check.py').write_text(s)
