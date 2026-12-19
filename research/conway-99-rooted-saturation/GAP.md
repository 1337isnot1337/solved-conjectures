# A gap above the spectral interval

Under the hypotheses on integrality, symmetry, size 84 and row sum 12 in [Theorem 1](README.md), the interval can be enlarged slightly. It suffices to impose

```math
(\theta-3)(\theta+4)\le 1/25
```

on every eigenvalue off the constant vector. Thus an approximate solution inside this enlarged interval is already an exact solution. The loosened constraint alone gives no candidate.

Keep $C,H$ as in Theorem 1. On the sum-zero space $`c=12-\theta-\theta^2`$ is now between $-1/25$ and $49/4$. Thus

```math
-14I\preceq H\preceq 1051I,
\qquad H^2\preceq 1037H+14714I,
```

by bounding $`343c-28c^2`$ and then expanding $`(H+14I)(1051I-H)`$. Both inequalities hold on constants as well. The diagonal argument in Theorem 1 still forces $`C_{ii}=2`$, so $B$ is simple. This time the constraint

```math
-14\le H_{ii}=52-28\sum_{j\ne i} C_{ij}(C_{ij}-1)
```

allows a defective row with exactly one off-diagonal entry equal to $2$ or $-1$, with all others in $`\{0,1\}`$. Such a row would have $`H_{ii}=-4`$, giving

```math
(H^2)_{ii}\le 14714-4\cdot1037=10566 .
```

Here is an incompatible lower bound. For any off-diagonal $`a=C_{ij}`$, the entry $`z=H_{ij}`$ satisfies $`z\equiv 7a+10\pmod {28}`$. On each of the four residue classes the following minima come from the closest representatives to $-4$.

| $a$ | $-1$ | 0 | 1 | 2 |
| --- | --- | --- | --- | --- |
| Minimum of $`(z+4)^2`$ | 49 | 196 | 49 | 0 |

The off-diagonal row of $C$ sums to 22. If the exception is $-1$, the other entries include 23 ones and 59 zeros. If it is 2, they include 20 ones and 62 zeros. Since $H$ has row sum zero and $`H_{ii}=-4`$,

```math
(H^2)_{ii}=\sum_j (H_{ij}+4)^2-84\cdot16
\ge \min(24\cdot49+59\cdot196,20\cdot49+62\cdot196)-1344
=11396 .
```

This contradiction rules out every defective row.

Now $`C=2I+E`$ as before. The tests using $`H+14I`$ give $`\lvert H_{ij}\rvert\le66`$. The codegrees are between 10 and 13 on edges of $E$ and between 1 and 5 off edges. For independent triples their sum is at most $`\lfloor(720+42)/56\rfloor=13`$. The proof of Theorem 1 applies with these slightly weaker bounds. The three closed neighborhoods would still occupy at least $`33-(13-3)=23`$ of 22 positions and $E$ is still connected. The reconstruction forces the exact interval.

The arithmetic is checked in [the main checker](check.py). This is a uniform bound. No optimality is asserted.
