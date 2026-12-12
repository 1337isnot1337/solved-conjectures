import os
from pathlib import Path
p=Path(os.environ['f'])
d=Path(__file__).parent
def save(name,s):
    (d/name).write_text(s)
s=(d/'eight.md').read_text()
a=s.index('First suppose $`M=6')
b=s.index('## Three-position fact',a)
save('eight.md',s[:a]+(d/'extension.txt').read_text()+'\n'+s[b:])
s=(p/'middle.md').read_text()
s=s.replace('12\\le r','11\\le r').replace('in uniformity eleven','in uniformity ten').replace('9\\le N\\le13','8\\le N\\le13').replace('11\\le q','10\\le q')
s=s.replace('are at most P and those given', 'are at most P, allowing $`P+s`$ for its first point, and those given')
s=s.replace('This proves the assertion. In the pair case',r'''This proves the assertion, with the extra property that at least three points remain outside the closure. In particular, if exactly three increments over A are at most $`1/N`$, those three points still have increments at most $`1/N`$ given their entire complement.

In all applications of the block lemma below include its [eight-position extension](eight.md) when $`N=8`$. In the pair case''')
s=s.replace(r'N-q/2\ge 7/2',r'N-q/2\ge3')
s=s.replace('If used it comes first in Y, as required by condition 3.',r'''If used it comes first in Y, as required by condition 3. For $`N=8`$ its increment given Z is above $`T\ge1/10`$, and the extra property of the starting pair applies when exactly three increments over Z are at most U. In every other use of the block lemma with a triple Z and $`N=8`$, its threshold t is $`T\le1/9`$ and there is no distinguished point.''')
s=s.replace(r'1-(N-1)T\le3/q\le P`$. Thus condition 4 holds as well by supermodularity.',r'''1-(N-1)T\le3/q\le\min\{P+s,1/3\}`$. For $`q=10`$ use $`s\ge1/8-1/9`$. On R the increments given $`Z\cup B`$ are at most T since R consists of the two points outside the closed set C. Thus condition 4 holds by supermodularity.''')
save('middle.md',s)
s=(p/'middle-heavy.md').read_text().replace(r'11\le q',r'10\le q')
a=s.index('**At most four candidates.')
b=s.index('**At least five candidates.')
s=s[:a]+r'''**At most four candidates.** If $`M=2`$ then $`q=10,11`$ and $`k=2`$. At least three points have $`v(y)\le U`$ since
```math
 N-2-(2/3-2/q)/U>2 .
```
Use the two points in E for the last pair and one of these extra points for the first point of Y. We have $`L'\lt4T-1/3`$, so every v increment is at most $`T+L'\lt P`$. Complete B arbitrarily outside Y. The increment bound also gives the two terminal inequalities in condition 4.

For $`3\le M\le4`$ we have $`L'\lt6/(q-1)-1/3\le1/3`$. Include in B all points outside S with $`v(x)>P`$. There is at most one since each costs more than $`1/6`$ in the residual function. Complete B outside E. All v increments are at most $`T+L'\le D`$ and those on E are at most $`L'\le1/3`$. At most one point of E can have increment above P given $`Z\cup B`$ since each failure costs above P in the residual function. For $`M=3`$ there are none since $`L'\lt5/(q-1)-1/3\le P`$. Use any three passing points in E for Y. This proves the required bounds, since conditioning on Z or z gives no larger increments than conditioning on S.

'''+s[b:]
s=s.replace('q=11,12,13','q=10,11,12,13').replace(r'N-b\ge6',r'N-b\ge5')
a=s.index('Take one point in J')
s=s[:a]+r'''Choose a triple Z with all outside increments at most $`1/3`$, leaving at most three points of J outside Z.

* For $`|J|\le4`$ take any point in J. Complete it by the two-position fact at threshold $`1/3`$ on the rest.
* For $`|J|=6`$ do the same but choose the two further points within J by applying the fact on the five points left in J.
* For $`|J|=5`$ take one point outside J and use that fact within J after fixing this point.

In the last two cases all outside increments at points not in J are below $`1/3`$ since even the increment given all other points is below $`1-w(J)`$, or at most that quantity if equality holds. This proves condition 1.

Among the points outside $`J\cup Z`$ there are strictly more than
```math
 N-3-(1/3-T)/T\ge 2q/3-4>2
```
with increment at most T over Z, by summing their increments over $`J\cup Z`$. Reserve three such candidates for Y, or four if $`q=14`$. Choose B containing $`J\setminus Z`$ and avoiding the reserved points. Every increment on any point outside $`Z\cup B`$ is at most $`1-w(J)\lt1/3-T`$, even given its entire complement.

This gives condition 2 and the terminal bounds, since $`P\ge1/3-T`$ for $`q\le13`$. For $`q=14`$ we need the bound P also on X. If a point outside $`J\cup Z`$ has increment above P given Z, include it in B. This is possible since $`b=4`$ and at most one point can have this property. Such a point is not reserved. Among the four reserved points at most one can have increment above P given $`Z\cup B`$, by summing increments over this set. Keep three that pass. This gives the remaining conditions and completes the construction.
'''
s=s.replace('since even the increment given all other points is below $`1-w(J)`$, or at most that quantity if equality holds.', 'since even the increment given all other points is at most $`1-w(J)`$.')
save("middle-heavy.md",s)
