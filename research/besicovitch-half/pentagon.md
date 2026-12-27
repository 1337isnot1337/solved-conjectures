# A winning packing for every admissible pentagon

This note concerns the [one-stability problem](https://arxiv.org/pdf/2404.17536v2#page=8). Set $`c=9/7`$, so $`c<c_0`$ for the constant in [the trapezoid example](https://arxiv.org/pdf/2404.17536v2#page=30). Suppose five points in the plane have consecutive distances at most one, cyclically, and the other distances at least $`c`$. Let $`e_i=|P_i-P_{i+1}|`$ and $`d_i=|P_i-P_{i+2}|`$, with indices modulo five.

**Claim.** For every choice of one vertex as the origin there is a packing passing at least one of the two tests below.

A packing consists of disjoint open balls of positive radii at most one at some of these points. We seek a packing with $`c`$ times the sum of the radii strictly greater than the diameter. A second sufficient test allows comparison with $`1/2+R`$, where $`R`$ is the maximum of distance to the origin plus radius at the centres used. For that test any one of the five vertices may be the origin, and the packing may depend on this choice.

## Convexity and a bound for the shortest edge

Write the points as $`A,B,C,D,E`$ in the given order with $`A=(-t/2,0)`$, $`B=(t/2,0)`$, $`u=c^2-1=32/49`$. Here $`t>0`$ follows from $`AC\ge c>BC`$. Since $`AC^2-BC^2\ge u`$ and $`BE^2-AE^2\ge u`$,

```math
C_x\ge u/(2t),\qquad E_x\le -u/(2t).
```

Both $`C,D`$ and $`E,D`$ are at most one apart, so $`|D_x|\le1-u/(2t)\lt t`$ because $`2t(1-t)\le1/2\lt u`$. The nearer end of the base in horizontal projection is at horizontal distance at most $`t/2`$ from $`D`$. Both $`AD,BD`$ are at least $`c`$, so, reflecting if needed,

```math
D_y\ge\sqrt{c^2-t^2/4}>1.
```

This puts $`C,D,E`$ strictly above the line $`AB`$. Apply this argument at every side. All sides are exposed edges of the convex hull, so the pentagon is strictly convex in the listed order.

In fact $`t>3/8`$. Otherwise $`D_y>127/100`$ and $`u/(2t)\ge128/147>87/100`$. Hence $`C_x-t/2`$ and $`-E_x-t/2`$ exceed $`87/100-3/16`$. As $`BC,AE\le1`$, both $`C_y,E_y`$ are below $`74/100`$. At least one of $`C,E`$ differs from $`D`$ horizontally by more than $`87/100`$, so its squared distance from $`D`$ exceeds $`(87/100)^2+(53/100)^2>1`$. This is impossible.

## Four consecutive points

Use $`a=AB,\ b=BC,\ x=CD,\ D_1=AC,\ D_2=BD,\ Q=AD,\ s=a+x`$. There is a winning packing on these four vertices if

```math
(2c-1)s>D_1+D_2,\qquad (c-1)s+b>Q.
```

Indeed $`s>18/11`$, $`\min(a,x)>7/11`$, $`b>2-c=5/7`$. We have $`s<b+Q`$, since otherwise $`2Q<cs\le2c`$. Choose the four radii with

```math
r_A+r_B=a,\quad r_C+r_D=x,\quad r_B+r_C=b,\quad
r_A+r_C=z=(s+D_2-D_1)/2 .
```

Then $`z,s-z<c(s-1)\le c`$ by the first strict inequality and $`D_1,D_2\ge c`$. Thus both are greater than $`s-c(s-1)\ge 2-c`$. Consequently $`|r_A-r_B|=|z-b|`$ and $`|r_C-r_D|=|b-(s-z)|`$ are at most $`2c-2=4/7`$. The radii are positive and at most one. Also $`r_A+r_D=s-b<Q`$. All disjointness constraints hold. The three side terms in the diameter are at most $`2<cs`$. The two diagonal terms are $`(s+D_1+D_2)/2<cs`$ and the remaining term is $`Q+s-b<cs`$.

## Geometry for an interval check

Use closed intervals for the ten distances, with $`e_0`$ smallest and $`e_1\le e_4`$ by reflecting the order. For each cyclic starting index use $`A,B,C,D,E`$ as above. All square roots may be bounded by rounding the lower endpoint down and the upper endpoint up. The triangle inequality gives $`AC\le AB+BC`$, and Ptolemy gives $`AC\cdot BD\le AB\cdot CD+BC\cdot AD`$. All quantities are positive, so rearranging either gives one-sided bounds.

In the base coordinates, set $`f=C_x,\ g=-E_x`$. Then

```math
f=\frac{AC^2-BC^2}{2AB},\quad
g=\frac{BE^2-AE^2}{2AB},\quad
C_y^2=BC^2-(f-AB/2)^2,\quad
E_y^2=AE^2-(g-AB/2)^2 .
```

Both heights are at least $`\sqrt{c^2-AB^2/4}-1`$. Use $`CE^2=(f+g)^2+(C_y-E_y)^2`$ and the consequence

```math
2AB\cdot CE\ge AC^2+BE^2-BC^2-AE^2 .
```

For the second coordinate system, place $`A,C`$ at $`\pm AC/2`$ on the horizontal axis in increasing order. The new abscissas of $`B,D`$ are $`v=(AB^2-BC^2)/(2AC)`$ and $`w=(AD^2-CD^2)/(2AC)`$, respectively. Compute their unsigned heights $`h_B,h_D`$ from the distances to each end and intersect the two answers per point. Since $`B,D`$ lie on opposite sides by convexity, use

```math
BD^2=(w-v)^2+(h_B+h_D)^2 .
```

## Assignment tests

For a subset $`S`$ of the five centres let $`l_{ij},u_{ij}`$ bound the distances from below and above. For a proposed diameter bound $`T\ge2`$, set $`w_{ii}=2`$, $`w_{ij}=\min(l_{ij},T-u_{ij})`$ for distinct indices. The maximum sum of signed radii under $`r_i+r_j\le w_{ij}`$ for all ordered pairs is half the minimum assignment cost. Indeed summing the constraints along a permutation proves the upper bound. In the converse direction average the two optimal assignment potentials at each vertex and use symmetry of the costs. Discard nonpositive radii. The sum can only increase, and the remaining balls satisfy the cap, disjointness and diameter conditions. This uses assignment duality as in [Eppstein's sum of radii problem](https://arxiv.org/abs/1607.02184), with the additional diameter constraints in the costs.

Any four-cycle in an assignment can be replaced by the cheaper of its two alternating pairs of transpositions. Cycles of length at least six cannot occur here. A permutation therefore need be retained only if it has no four-cycle, and identical multisets of unoriented edges give the same cost.

For each such permutation its cost is a minimum of affine expressions $`a_k+kT`$. Start with $`2`$ for every fixed point and $`l_{ij}`$ for every other arc, counting multiplicity. Only arcs with $`u_{ij}>1`$ need be considered for replacements. Subtract the $`k`$ largest $`l_{ij}+u_{ij}`$ among those arcs to get the smallest constant term for that $`k`$, for each possible $`k`$. Take the minimum constant for each slope across permutations. We need

```math
9a_k>(14-9k)T
```

for each slope present. Equivalently $`\min(45a_0,126a_1)`$ must exceed $`140`$ as well as $`-630a_k/(9k-14)`$ for every $`k\ge2`$, omitting absent terms.

For the radial test write $`F(S)=a_0`$, and $`F(\varnothing)=0`$. Use the costs without diameter restrictions, but also allow the diagonal choice $`2(R-u_{Oi})`$. A sufficient test is $`R_*=(cF(S)-1)/2>0`$ and

```math
F(S\setminus J)+\sum_{i\in J}2(R_*-u_{Oi})>F(S)\qquad
(\varnothing\ne J\subseteq S).
```

Indeed, at $`R=R_*`$ each permutation expression with at least one radial diagonal has strict slack above $`(2R+1)/c`$. All these finitely many inequalities persist at an $`R`$ slightly smaller, while the expressions with no radial diagonal then also satisfy the strict inequality. Again use duality and discard nonpositive radii. A radial test must pass for each possible origin, whereas the diameter test works independently of the origin.

## Exhaustion of the intervals

The [C++17 checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/pentagon.cpp) starts with $`3/8\le e_i\le1`$, $`9/7\le d_i\le2`$. Any valid pentagon has a labelling satisfying the two order restrictions. Three passes of the geometric inequalities contract each box. A contradiction of bounds discards the box. The four-consecutive-point test uses lower bounds for its left sides and upper bounds for its right sides. The assignment tests first try all five points, then each four-point subset. A radial win is accepted only after finding a suitable subset separately for every one of the five choices of origin.

If no test succeeds the program bisects a nontrivial interval at an interior grid point, keeping both closed halves. If it cannot do so, reaches a depth limit or exhausts its work budget without deciding every box, it reports failure. The recursion returns success only if every leaf has been discarded.

Distances are stored in units of $`1/N`$ with $`N=7\,000\,000`$. The program stores signed 64-bit integers. For a square root the floating point value only starts the search. Integer comparisons correct it to the floor. In bounds on a height, negative radicands are replaced by zero before taking a root. Lower endpoints use the floor and upper endpoints one unit above the floor. For a quotient of positive quantities use the lower numerator over the upper denominator on the low side and the upper numerator over the lower denominator on the high side. For a signed numerator in the diagonal projection, choose the denominator according to sign and pad both ends by one unit. Negative lower bounds on already positive sides need no precision.

Here are bounds on integer sizes. All input distances are at most $`2N`$ and each base at least $`3N/8`$. The two projected coordinates from an edge have magnitude at most $`6N`$ each. In either coordinate system arguments of squaring have magnitude below $`16N`$ and no sum of squares reaches $`2(16N)^2`$. Products used to tighten lengths or ratios are smaller still. The assignment costs use at most five entries. Even with the missing-cost sentinel $`500N`$, products with the integer coefficients in the comparisons are bounded by $`10^7 N`$. These bounds fit into the signed range.

With a C++17 compiler the ordinary invocation in the directory of the checker is

```sh
g++ -std=c++17 -O2 pentagon.cpp -o pentagon
./pentagon 750000 2
```

The run gave

```text
passed=1 calls=90835 invalid=2814 path=19015 full=17281 four=0 radial=6308 depth=50
```

Thus no interval box remains, proving the stated claim by an integer calculation.

Combining this with the [four-point result](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/cycle.md) and [five-point reduction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/quad-plus.md) gives a winning packing for every one-stable set containing the origin with at most five points whenever the doubled parameter is greater than $`c_0`$. Indeed in the remaining pentagon the diagonal lower bounds are stronger than $`9/7`$, and increasing the coefficient on the sum of radii preserves a strict win. This does not settle larger configurations or give the one-half threshold.
