# Every one-runner extension of the 82-runner cover

[Six bounds and local formulas](LOCAL-COVERS.md) · [Fixed data](local-covers.json) · [Checker](check_local_covers.py)

Keep the speeds and shifts of the 82-runner row fixed. Its maximum $g=1/84$ is exactly the threshold for a strict 83-runner counterexample. Let $G(w,s)$ denote the maximum after adding a runner with any unused positive integer speed $w$ and any phase $s$ modulo one. Put

```math
 Y=\frac{84913}{7140000},\qquad h=g-Y=\frac{29}{2380000}.
```

**Classification.** A strict extension $G(w,s)\lt g$ occurs exactly when

```math
 w\equiv84m\pmod{168000},\qquad -5\le m\le5,\quad m\in\mathbb Z,
```

and, writing $z$ for the representative of $s+m/2$ in $[-1/2,1/2)$,

```math
 A=\left|z-\frac{7m}{2000}\right|\lt g,\qquad
 C=\left|z+\frac{2m}{2000}\right|\lt g.
```

Each of the eleven classes allows a nonempty open interval of phases. For all strict extensions the exact maximum is

```math
 G(w,s)=\max\left\{Y,\ \frac{wg+2A}{w+2},\ \frac{wg+74C}{w+74}\right\}.
```

Every other extension has maximum $g$. In particular $w=168000k$ for any positive integer $k$ and $`\lvert z\rvert\lt g`$ gives maximum $`(wg+2\lvert z\rvert)/(w+2)`$. These examples have distinct primitive speed sets since the seed already contains 2 and 3.

**Optimum.** The minimum is $Y$. It is attained exactly for $w=84m$ with $m=2,3,4$, and then exactly on the closed interval

```math
 \frac{7m}{2000}-Y+\frac{wh}{2}\ \le z\le -\frac{2m}{2000}+Y-\frac{wh}{74}.
```

This is a constrained optimum. The separately constructed 83-runner row has the smaller maximum $3/254$. For background on adding a runner to fixed data see [Fang's MathLab project on the 57-runner example](../../results/shifted-lonely-runner-counterexamples/FROZEN_EXTENSION.md).

## The contact times force the speed classes

The [local proof](LOCAL-COVERS.md#finite-checks) identifies the 46 times in a period attaining $g$. At each such time $t$ two old runners $u,v$ have signed displacements $+g,-g$ from the corresponding integers. The [checker](check_local_covers.py) writes each time as

```math
 t=\frac{1000a+d}{168000},\qquad a\ \text{odd}.
```

The table gives all offsets $d$ and, for each offset, the minimum of $u$ and the minimum of $v$. These two minima agree and are denoted by $p_d$.

| $d$ | $-7$ | $-2$ | $-1$ | $0$ | $1$ | $2$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $p_d$ | 2 | 22 | 10 | 34 | 58 | 74 |

Strict improvement is equivalent to $`\lVert wt+s\rVert\lt g`$ at all contacts. Indeed, these are the only old maxima and the new score is continuous on the circle.

Three contact times are $5/168,11/168,31/168$. Thus both $6w$ and $26w$ must be within **strictly less than 4** of a multiple of 168, by subtracting phases. The first forces $28\mid w$ since both integers compared are divisible by 6. The second then forces $168\mid26w$, hence $84\mid w$.

Write $w=84M$ and choose $m\equiv M\pmod{2000}$ with $-1000\le m\lt1000$. At each contact the new phase is congruent to $`z+md/2000`$ modulo one. Offsets 0 and 1 give $`\lvert z\rvert\lt g`$ and $`\lvert m\rvert/2000\lt 2g`$, hence $`\lvert m\rvert\le47`$. All six expressions $`z+md/2000`$ now lie in $(-1/2,1/2)$. Offsets $-7,2$ give $`9\lvert m\rvert/2000\lt 2g`$, or $`\lvert m\rvert\le5`$. Conversely, the two endpoint inequalities imply all six by interpolation. The separation of their centers is at most $45/2000\lt2g$, proving nonemptiness.

## From the gaps to the exact maximum

For $Y\le y\lt g$, the times when every old runner has distance greater than $y$ form 46 open gaps, one per contact,

```math
 \left(t-\frac{g-y}{u},\ t+\frac{g-y}{v}\right).
```

At $y=Y$ this is a finite rational check. Sort and merge the closed old arcs at radius $Y$ in $[0,1]$ and compare the complement with the displayed intervals. For every other old runner of speed $b$, the checker verifies $`\lVert bt+s_b\rVert\gt g+bh/2`$ at the contact. Thus it stays above $g$ on the whole gap, since $u,v\ge2$. The two incident runners keep their signs and nearest integers there since $`0\lt g-166h/2\lt g+166h/2\lt1/2`$. Shrinking each gap as $y$ increases therefore gives the stated formula.

Assume a strict extension. To have $G(w,s)\le y$ the new runner must cover each gap and, by continuity, its closure. Conversely this suffices. Its signed phase at the contact is $r_d=z+md/2000$. The lifted positions on the gap must stay in the same interval about an integer, since those intervals are disjoint. Checking both ends gives

```math
 \frac{w(g-y)}u-y\le r_d\le y-\frac{w(g-y)}v.
```

For all gaps with offset $d$ together this says $`\lvert r_d\rvert+w(g-y)/p_d\le y`$. Only the extreme offsets matter. Indeed, for each table entry

```math
 \frac9{p_d}\le \frac{2-d}{2}+\frac{7+d}{74}.
```

Use the same weights $(2-d)/9,(7+d)/9$ to interpolate $r_d$ between $r_{-7}$ and $r_2$, then apply the triangle inequality. The two remaining conditions are precisely $`y\ge(wg+2A)/(w+2)`$ and $`y\ge(wg+74C)/(w+74)`$.

Finally $G(w,s)\ge Y$. For $w\ge167580$ take $y=Y$ in the necessary gap inequalities. Since $wh\gt2Y$, even the offset with $p_d=2$ rules out $G(w,s)\le Y$. In the remaining classes the only possible speeds are $84m$ with $m=2,3,4,5$ since 84 is taken. At $`t_0=867971/4760000`$ the old minimum is $Y$ and $`\lVert84mt_0-m/2\rVert\gt Y+g`$ for all four choices, by direct checks. As $`\lvert z\rvert\lt g`$, the added runner leaves this minimum unchanged. This proves the formula.

For these four speeds attaining $Y$ is equivalent to $`A\le Y-wh/2`$ and $`C\le Y-wh/74`$. Their intervals intersect in the stated range for $m=2,3,4$ and are disjoint for $m=5$. This proves the optimum and completes the classification.
