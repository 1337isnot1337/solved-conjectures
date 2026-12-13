# Every optimal shift at speeds 2, 3, 4, 5, 6, 8

[Blanco, Criado and Santos, Proposition 5.12](https://arxiv.org/abs/2603.24784v4) prove that $G(2,3,4,5,6,8)=2/15$ and exhibit a minimizing shift. Here we find **all** the shifts attaining that value. This part does not require a search over other tuples.

**Theorem.** In increasing speed order, up to translating time and simultaneously negating the shifts, the full set is

```math
 s=\frac1{1800}(2a,0,-4b,-5c,-720,-320)\pmod 1,
 \qquad
 20\le a\le40,\quad b\ge175,\quad c\le-17,\quad b-c\le198 .
```

Thus a segment times a triangle suffices. All parameters are real and all boundary points are included.

## The two possible contact cycles

On a time circle of length 1800 the closed intervals from speed $i$ have centers $c_i+1800k/i$ and half-length $240/i$, where $s_i=-ic_i/1800$ modulo one. Write $p_i=1800/i$ and $r_i=240/i$. By the known value, the shifts minimize exactly when the intervals cover the circle.

At a covering, choose an interval continuing strictly to the right at each right endpoint. Such a continuation exists because there are only finitely many intervals in a period. Conversely, these continuations suffice for coverage since an uncovered gap must start at a right endpoint. Draw $i\to j$ for a chosen continuation that starts exactly at the endpoint. The graph must have a directed cycle. Otherwise move the centers by small increments strictly decreasing along its arrows, preserving all strict inequalities. Then each right endpoint is strictly inside its chosen continuation, so the intervals still cover after a small common proportional shrink, contradicting the minimum.

A contact means

```math
 c_j-c_i\equiv r_i+r_j\pmod{\gcd(p_i,p_j)} .
```

Summing along a simple directed cycle $C$ shows that $`15\gcd_{i\in C}(120/i)`$ divides $`4\sum_{i\in C}120/i`$. Among $60,40,30,24,20,15$ the only possibilities are $40,20,15$ and $60,40,30,20$. Indeed the sum must be divisible by 15, excluding 24 by reduction modulo five. The two entries 40 and 20 must occur together or both be absent. Without them a subset of $60,30,15$ divided by its gcd sums to at most seven. With them, divide by five, giving $8,4$ and a subset of $12,6,3$. The sum must be 15 or 30, giving the asserted alternatives.

## Four speeds cannot form the cycle

Translate to $c_3=0$ and reverse time if necessary. Here are the possibilities, with centers and a gap in their union.

| Directed cycle | $(c_2,c_3,c_4,c_6)$ | Gap |
| --- | --- | --- |
| $3\to2\to4\to6\to3$ | $(200,0,380,180)$ | $(1420,1640)$ |
| $3\to2\to6\to4\to3$ | $(200,0,10,60)$ | $(700,850)$ |
| $3\to2\to6\to4\to3$ | $(200,0,160,60)$ | $(700,920)$ |
| $3\to2\to6\to4\to3$ | $(200,0,310,60)$ | $(1300,1520)$ |
| $3\to4\to2\to6\to3$ | $(20,0,290,180)$ | $(1420,1580)$ |

To obtain the table, take $c_2=200$ in the first two orders using translations by 600. The first order forces $c_4=380$ modulo 450 and $c_6=180$ modulo 300. The second forces $c_6=60$ modulo 300 and $c_4=10$ modulo 150. For the last order set $c_4=290$ modulo 450 using translations by 600. Then $c_2=470$ modulo 450 and $c_6=180$ modulo 300, and the contact from 2 to 6 selects $c_2=20$ modulo 900. The gaps follow by subtracting and adding $120,80,60,40$ to the repeats of the four centers.

Speeds 5 and 8 together cannot cover a connected interval longer than $96+60=156$. Their intervals have lengths 96 and 60, and the gaps between consecutive intervals of either speed exceed the other length. Thus only the second row is possible. In that row $(1600,1720)$ is also uncovered by the four speeds. To cover $[700,850]$ with 5 followed by 8 requires centers in $[742,748]$ and $[820,826]$ respectively. In the reverse order the centers of 8 and 5 must belong to $[724,730]$ and $[802,808]$ respectively. In both cases their repeats with periods 360 and 225 miss 1661. This eliminates the four-cycle.

## The three-cycle forces all three parameters

Orient it as $3\to6\to8\to3$. Take $c_3=0$. Then $c_6=120$ modulo 300, and $c_8=40$ modulo 75. Translating by a multiple of 600 fixes $c_8=40$ modulo 225. Merge the intervals of these three speeds. The gaps have closures

```math
 [160,235],\ [295,380],\ [760,910],\ [970,980],\quad
 [1060,1120],\ [1420,1580],\ [1660,1720].
```

The closed union from 2, 4 and 5 must contain all seven closures. Speeds 2 and 4 repeat after 900, whereas speed 5 cannot cover both $x$ and $x+900$ since these are opposite modulo 360. Consequently speeds 2 and 4 together cover

```math
 A=[160,220],\qquad B=[760,820]
```

since these intervals and their translates by 900 are contained in the listed closures.

Modulo 900 the separation of the interiors of $A$ and $B$ is at least 240. Thus speed 2, of interval length 240, cannot meet both interiors. Speed 4 must cover one entire interval. It cannot cover both since their centers differ by 150 modulo 450 up to sign and its interval length is 120. If speed 4 covers $A$ then $160\le c_4\le220$, missing $B$ entirely. If it covers $B$ then $310\le c_4\le370$, missing $A$ entirely.

* In the second case speed 2 covers $A$, so $100\le c_2\le280$. Both speeds miss $[520,680]$ modulo 900. Thus speed 5 alone must cover $[1420,1580]$, impossible.
* In the first case speed 2 covers $B$, so $700\le c_2\le880$. Speeds 2 and 4 both miss $[295,380]$, so speed 5 covers it, giving $-28\le c_5\le-17$ modulo 360. Speeds 4 and 5 now miss $[760,910]$ and $[970,980]$, so $860\le c_2\le880$. Only speed 4 can cover $[160,235]$, giving $c_4\ge175$. Finally $[1420,1580]$ must be covered by speed 5 followed by speed 4. Their intervals must meet, so $c_4+1350-60\le c_5+1440+48$.

Write $c_2=900-a$, $c_4=b$, $c_5=c$. These are exactly the claimed restrictions. Conversely, the restrictions imply $b\le181$ and $c\ge-23$. In the displayed order of the seven gaps, speeds 4, 5, 2, 2, 4, the pair 5 then 4, and 2 cover their closures. This proves sufficiency as well.

[Six-speed classification](SIX.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/110)
