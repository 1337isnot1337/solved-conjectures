# The six-speed shifted lonely runner problem

[All minimizing shifts](SIX-PHASES.md) · [Finite cases](check_six_small.py) · [Unbounded tail](check_six.cpp) · [Audit and sources](SIX-AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/110)

## The complete list

For six distinct positive integers $v_i$ let

```math
 G(v)=\min_{s\in(\mathbb R/\mathbb Z)^6}\max_{t\in\mathbb R/\mathbb Z}
       \min_{1\le i\le6}\|s_i+t v_i\| ,
```

where the norm is distance to the nearest integer. Normalize by ordering the speeds and dividing by their greatest common divisor. These operations just relabel the coordinates and reparametrize time.

**Theorem.** The list of counterexamples proposed by Blanco, Criado and Santos is complete. Exactly 23 normalized tuples have $G(v)\lt1/7$ and exactly 21 have $G(v)=1/7$. They are precisely the [listed tuples](check_six_small.py) of their [companion data](https://github.com/criado/shifted_lonely_runner_conjecture_counterexample/blob/fd0dbc5f2c7450ae8d7b784e855019507d5a8efd/output/n6_s90.out). In particular the largest speed sum of a counterexample is 31. The largest sum in the equality list is 53.

The global minimum $\Gamma(6)$ is $2/15$. Its unique normalized speed tuple is $(2,3,4,5,6,8)$. Up to translation of time and simultaneous negation, all the minimizing shifts in this order are

```math
 \frac{(2a,0,-4b,-5c,-720,-320)}{1800}\pmod 1,
 \quad 20\le a\le40,\quad b\ge175,\quad c\le-17,\quad b-c\le198 .
```

In particular the consecutive speeds are no longer optimal at six runners.

**Attribution and dependence.** [Blanco, Criado and Santos, Proposition 5.12](https://arxiv.org/abs/2603.24784v4) give the value at the displayed tuple, the larger $9/67$ at consecutive speeds and the counts through speed sum 90. They suggest completeness after Proposition 5.13. We invoke their Proposition 5.12. The proof below verifies that none of the other 22 strict cases attains $2/15$ and, crucially, that **every primitive tuple of sum greater than 90 has $G(v)>1/7$**. The [contact argument](SIX-PHASES.md) determines the shifts. This settles the six-speed question for unbounded integer speeds. The [existence question](https://arxiv.org/abs/2608.13599v3) still has [unresolved sizes](SOURCE-CHECK.md).

## 1. The finite part

The [first program](check_six_small.py) uses the tuples only. For the threshold $a/b$ use a time circle of integer length $T=6bL$ with $L$ the least common multiple of the six speeds. Denote by $p_i=T/v_i$ and $r_i=ap_i/b$ the period and half-length of the intervals of speed $v_i$. The shift is encoded by the center $x_i$ modulo $p_i$. We can take $x_1=0$ and $0\le x_i\le p_i$.

A closed cover of the circle exists for these centers exactly when every right endpoint has a continuation to its right. For a strictly smaller gap all the intervals at this threshold can be taken open. Then each right endpoint lies in the interior of some other interval. Conversely this condition suffices, since a gap or uncovered point has a right endpoint of some interval immediately to its left or at the point. Compactness also allows all radii to shrink slightly in the strict case.

For the right endpoint $x_i+kp_i+r_i$, choose a continuing interval centered at $x_j+hp_j$. With $z=kp_i+r_i-hp_j$ the constraints are

```math
 x_j-x_i\le z+r_j,\qquad x_i-x_j\lt r_j-z .
```

In the open case the first inequality is strict too. Take $0\le k\lt v_i$ and $-1\le h\le2v_j$. This covers all possible continuations since the tested endpoints are between zero and $2T$ and $0\le x_j\le p_j$. One speed cannot continue its own intervals.

For fixed choices these are difference constraints, with all right sides divisible by six. We can subtract one from each strict bound and make it weak. Indeed, along each simple directed cycle of constraints the sum of the bounds must be nonnegative, and at least six if any inequality on it is strict. Such a cycle has at most six edges. The tightened system thus has no negative cycle whenever the original is feasible. Shortest path distances from vertex 1 give a solution to the tightened system. The reverse implication is immediate.

The program closes the upper bounds on $x_j-x_i$ by shortest paths. It rejects a negative cycle, skips a disjunction already implied and removes options contradicting the reverse bound. It then branches on every remaining continuation of a most constrained endpoint. At a success it independently merges the actual integer intervals. For a strict witness it first shortens each half-length by $1/3$ in these units, preserving all continuations since the original strict slack was at least one.

This gives 23 distinct strict witnesses and 21 more distinct weak witnesses at $1/7$ in the published range. By the two counts of Proposition 5.12 this exhausts both lists, with equality on the second one. With closed intervals at $2/15$ there is no solution on the other 22 strict tuples. There are 16,191 search nodes in the witness checks and 43,326 in the exclusions.

## 2. A short-relation reduction

Permit independent coordinate sign changes, reflecting the corresponding shifts, and let $v$ be a primitive signed tuple with distinct nonzero absolute coordinates. Use a basis of the relation lattice

```math
 \Lambda=\{h\in\mathbb Z^6:h\cdot v=0\}.
```

Let $H_r$ have the first $r$ basis rows $h_i$. Write $S_r$ for its real kernel and $\Pi_r$ for orthogonal projection onto that kernel. Use $H_0$ empty and $\Pi_0=I$. The torus kernel of $H_5$ is the circle $tv$, since adjoining a row with dot product one against $v$ gives a unimodular matrix. Put $w=5/7$ and solve

```math
 H_5 x\equiv H_5(2s-\mathbf 1)\pmod 2,
 \qquad |x_j|\lt w .
```

Then the shifted line has a point with all distances strictly greater than $1/7$. Solvability for every right-hand side proves $G(v)>1/7$ by compactness and continuity.

Choose each next row with shortest nonzero projection in the projected lattice. It is primitive there, so every prefix extends to a basis. Set

```math
 b_i=\Pi_{i-1}h_i,\quad q_i=\|b_i\|_2^2,\quad
 D_r=\det(H_r H_r^{\mathsf T})=\prod_{i=1}^r q_i,\quad
 P_r=D_r\Pi_r .
```

Here $D_0=1$ and $`D_5=\|v\|_2^2`$ by the primitive cofactor formula and Cauchy–Binet. For each $h_j$, successively subtract multiples of $h_i$ for $i=j-1,\ldots,1$ so as to round its coefficient on $b_i$ to within $1/2$ of zero. This leaves the larger-index coefficients unchanged by orthogonality. The projected lattice at each step is discrete because projection onto a rational subspace has a rational matrix. A shortest nonzero projected vector extends to a basis by primitivity, and lifting that basis extends the previous rows. Size reduction gives

```math
 |b_i\cdot h_j|\le q_i/2\quad (i\lt j),\qquad
 q_{i+1}\ge3q_i/4,\qquad
 \|h_j\|_2^2\le q_j+\tfrac14\sum_{i\lt j}q_i .
```

Indeed the projection of $h_{i+1}$ onto $S_{i-1}$ is nonzero and has squared length at least $q_i$ by minimality, whereas the decomposition along $b_i,b_{i+1}$ bounds it by $q_i/4+q_{i+1}$. The final bound follows by summing the squared lengths of the orthogonal components.

### A joint correction of the last two equations

To fix a single next equation modulo two we need a multiple of $b_i$ of length at most $1/\sqrt{q_i}$. For the last two together we prove that a vector of squared length at most $2/q_4$ suffices.

In their plane choose orthonormal axes so the last two rows projected onto $S_3$, divided by $\sqrt{q_4}$, are $(1,0)$ and $(a,b)$ where $0\le a\le1/2$ and $b^2\ge1-a^2$, $b>0$. A row sign may be reversed here. The inequality for $b^2$ follows from the shortest choice at step four. In the coordinates of a correction multiplied by $\sqrt{q_4}$, the solutions of any two prescribed discrepancies are a translate of the lattice with basis

```math
 u=(2,-2a/b),\qquad z=(0,2/b).
```

Split a fundamental parallelogram along the diagonal $u+z$. Each of the two triangles has squared circumradius

```math
 (1+a^2/b^2)(1+(1-a)^2/b^2)
 \le \frac{2}{(1-a)(1+a)^2}\le2.
```

The formula follows from the three side lengths and area $2/b$. The last denominator is at least one since $a(1-a-a^2)\ge0$. Every point of a triangle is within its circumradius of some vertex. Indeed the barycentrically weighted average of the squared distances to the vertices equals the squared circumradius minus the squared distance to the circumcenter. This proves the joint correction estimate.

Use this last pair after fixing any intervening single equations. The corrections are orthogonal. Thus after $r$ solved rows the squared norm of the total remaining correction is at most $A_r/q_{r+1}$, where

```math
 (A_0,A_1,A_2,A_3,A_4)=(239/27,53/9,11/3,2,1).
```

Here $A_4=1$ is the single remaining equation and $A_r=1+4A_{r+1}/3$ for $r=0,1,2$. If $q_1\ge18$ then $A_0/q_1\lt w^2$, so we are done without enumeration. On the other hand $q_1\ge3$ by the speed conditions.

## 3. Certifying an entire family of completions

Fix a prefix $H=H_r$, $1\le r\le4$, with columns $c_i$, and a proposed lower bound $N$ on $D_{r+1}$. Use the upward rounded quantities

```math
 E_i=\frac1{3500}
 \left\lceil3500\sqrt{A_r(P_r)_{ii}/N}\right\rceil .
```

We only try a certificate when every $E_i\lt w$. For $r\le3$, it suffices to solve the first $r$ equations in the open box $`|x_i|\lt w-E_i`$. Indeed the remaining correction lies in $S_r$, so its $i$-th coordinate is bounded by the product of its norm and $`\|\Pi_r e_i\|_2`$. Section 2 bounds this product by $E_i$.

For a normal $\nu$ given by the signed cofactors of any $r-1$ independent columns, put $f_i=\nu\cdot c_i$. At these first three ranks our test for a chosen lift $y$ of the right-hand side modulo two is therefore

```math
 |\nu\cdot y|\lt w\sum_i |f_i|-\sum_i E_i|f_i| .
```

These inequalities describe the image under $H$ of the smaller open box. Indeed a facet of a zonotope is generated by the segments perpendicular to its normal and needs at least $r-1$ independent such segments. The strict inequalities give the image of the open box by shrinking a preimage of a slightly radially enlarged point.

### Sharper test in a plane

At rank four use instead

```math
 |\nu\cdot y|\lt w\sum_i |f_i|-2\max_i E_i|f_i| .
```

Here is why it suffices. Write $Z=H(-w,w)^6$. The new test puts $y$ and each $y\pm2E_i c_i$ in $Z$. The section

```math
 F=\{x:Hx=y,\ |x_i|\le w\}
```

is a polygon with interior in its affine plane. Its relative interior consists of the points satisfying every box bound strictly since $y\in Z$.

The minimum width of a polygon is attained perpendicular to an edge. Indeed between successive changes of supporting vertices the width as a function of angle has the form $A\cos\theta+B\sin\theta$ and is positive. Its second derivative equals minus the width, so there is no interior minimum. At a change at least one supporting line contains an edge.

Suppose that such an edge lies in $x_i=w$. Its normal inside the plane is $\Pi_4 e_i$, which is nonzero. Since $y+2E_i c_i$ lies in $Z$, take an open-box preimage and subtract $2E_i e_i$. This gives a point in the affine plane with $x_i\lt w-2E_i$ satisfying all the other box bounds. If it lies beyond the opposite face, interpolate toward the original edge. Since $2E_i\lt 2w$ we still get a point of $F$ with $x_i\lt w-2E_i$. For an edge in $x_i=-w$ use the opposite sign. The minimum width thus exceeds

```math
 \frac{2E_i}{\|\Pi_4 e_i\|_2}\ge 2\sqrt{D_4/N}\ \ge\ \frac{2}{\sqrt{q_5}} .
```

On this plane the last equation has gradient $b_5$ of norm $\sqrt{q_5}$. Its values on the relative interior consequently contain an open interval of length greater than two. Every remaining congruence is attained, as required.

### Check all lifts needed for the torus

For each rank we cover the fundamental cube $[-1,1]^r$ by dyadic boxes. A box with center $a/d$ and sup radius $1/d$ is certified if for a common integer vector $m$ the relevant strict inequalities hold with the left side replaced by

```math
 \frac{|\nu\cdot(a+2dm)|+\|\nu\|_1}{d}.
```

This proves the conditions for every point of that box. The verifier tries the unshifted interval and one neighboring translate in each coordinate, then subdivides as needed. Central symmetry halves the first subdivision. A failure or depth cut-off gives no exclusion. It simply increases the bound $N$ at which a certificate is sought. Width rounding uses integer square comparisons.

## 4. Reduction to an explicit finite list

The [second program](check_six.cpp) uses the recurrence

```math
 u=P_r h,\qquad D_{r+1}=h\cdot u,\qquad
 P_{r+1}=(D_{r+1}P_r-uu^{\mathsf T})/D_r .
```

Here $h$ is the proposed next row, treated as a column in the products. Indeed $`D_{r+1}=D_r\|\Pi_r h\|_2^2`$. Subtracting the orthogonal projection onto the line spanned by $u$ from $\Pi_r$ gives $\Pi_{r+1}$. Since $u^{\mathsf T}u=D_rD_{r+1}$, multiplying through gives the stated recurrence. All the $P_r$ are integral by the adjugate formula applied to the Gram matrix of $H_r$. The initial determinant range is $3\le D_1\lt18$. At every subsequent rank $r\le4$ the next determinant is at least

```math
 L=\left\lceil\frac{3D_r^2}{4D_{r-1}}\right\rceil .
```

At rank four raise the lower bound if necessary to

```math
 \left\lceil\frac{91^2D_4}
 {\max_{\varepsilon\in\{-1,1\}^6}\varepsilon^{\mathsf T}P_4\varepsilon}\right\rceil .
```

Indeed for the absolute speed sum to be at least 91, some sign vector must have $|\varepsilon\cdot v|\ge91$, and $v$ lies in $S_4$. Apply Cauchy–Schwarz to $\Pi_4\varepsilon$ and $v$ and recall $`D_5=\|v\|_2^2`$. Opposite signs give the same quadratic form.

Starting at $N=L$, increase $N$ by $\lceil N/4\rceil$ until Section 3 certifies the whole tail $D_{r+1}\ge N$. It remains to examine $L\le D_{r+1}\lt N$. For $r\lt4$ enumerate the next row among integer vectors satisfying

```math
 3\le\|h\|_2^2\le
 \left\lfloor\frac{N-1}{D_r}\right\rfloor+
 \sum_{i=1}^r\left\lceil\frac{D_i}{4D_{i-1}}\right\rceil .
```

This follows from size reduction in Section 2, including integrality of the squared length. The verifier tests this reduction, the determinant band and the following conditions.

* Make the first nonzero entry of each column positive and sort the columns lexicographically. These signed permutations preserve all the required properties. At each step only columns tied or zero so far need new constraints.
* For the first three rows demand that projection at each earlier stage have squared length at least that of the chosen shortest row at that stage. We deliberately omit these earlier shortest tests on row four, for the reason below.
* Each actual prefix has gcd of maximal minors one since it extends to a unimodular basis. The absolute values $|f_i|$ of Section 3 give the absolute maximal minors, with repetitions and zeros. Discard a prefix that forces a zero or repeated absolute speed, by testing whether the projections of $e_i$ or $e_i\pm e_j$ vanish.

### Reusing a prefix

At rank three when descent is required, and at rank four, the program can reuse a previously treated prefix with the same $D_{r-1}$ and the same $P_r$ up to signed coordinate permutations. The recorded array consists of $D_{r-1}$ and the full lower triangle of one signed permutation of $P_r$. It sorts by diagonal entries, permutes ties and chooses signs along spanning forests. Only equality of these full arrays allows reuse. Thus even a missed symmetry would just retain more cases.

To justify reuse, first align the coordinates. Equal $P_r$ implies equal $D_r$ by the trace, and also identical real row spaces. Both integer row bases generate the saturated lattice in that space by the maximal-minor condition. Their change of basis is unimodular. So any actual completion can be transferred to the retained prefix. In particular $q_r=D_r/D_{r-1}$ is unchanged. All later projected shortest choices and lengths depend only on the common kernel and the later rows. The test for all $D_{r+1}\ge N$ still applies, even if the new prefix used a different value of $N$.

At rank three reduce the fourth row again in the retained basis, then use any column symmetries still available for the ordering test. The size bound applies with the retained prefix lengths by orthogonal decomposition. Its earlier individual rows need not be shortest for this particular completion, which is why the extra shortest tests are omitted at this step. The lower bound for $q_4$ uses only the unchanged $q_3$. At rank four all remaining candidates are generated directly in the common plane.

### Enumerating the speeds in a plane

For $i\lt j$ let $W_{ij}$ be $(-1)^{i+j}$ times the determinant after deleting columns $i,j$ of $H_4$. Extend by skew symmetry and zeros on the diagonal. The columns of $W$ belong to $S_4$ by expansion of a determinant with a repeated row. Take $a,b$ with $W_{ab}\ne0$. Columns $a,b$ are independent by their coordinates at $a,b$, so every $v\in S_4$ satisfies

```math
 v_i=\frac{v_a W_{ib}-v_b W_{ia}}{W_{ab}}.
```

Up to overall negation take $v_a>0$ and try both signs for $v_b$. The constraints

```math
 v_j^2D_4\lt N(P_4)_{jj}\qquad(j=a,b)
```

follow by projecting $e_j$. Thus two bounded integer loops suffice. Retain integral, nonzero, pairwise distinct absolute coordinates with gcd one, absolute sum at least 91 and $`L\le\|v\|_2^2\lt N`$. Sort their absolute values and check each tuple just once.

## 5. Direct checks in the original shifts

Write the final tuple as $v_1\lt\cdots\lt v_6$. We use [Aoireumhal’s five-speed theorem](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/proof.en.md) as an external dependency. For any five distinct positive integer speeds and any shifts, a time exists with all distances at least $15/94$. The bound improves to $1/6$ unless the tuple is a multiple of $(1,2,3,4,5)$ up to permutation. Two filters follow.

1. If any five speeds have gcd $m>1$, first make these five distances strictly greater than $1/7$, using $15/94>1/7$. Translating time by multiples of $1/m$ preserves these distances. The remaining speed is coprime to $m$, so it has $m$ equally spaced phases in this orbit. An arc of length $2/7$ cannot contain them all.
2. Suppose $v_6>6v_5$ and the first filter did not apply. Unless the first five are consecutive starting at 1, their optimized value is at least $1/6$. Hence for every shift there is an open time interval of length $2(1/6-1/7)/v_5=1/(21v_5)$ on which they are all strictly good. Indeed the distances are $v_5$-Lipschitz. The sixth phase traverses more than $2/7$ on this interval. In the exceptional case the sum condition gives $v_6\ge76$. Then $2(15/94-1/7)v_6/5>2/7$ gives the same conclusion.

For the remaining tuples translate time to put $s_6=0$. A further translation by a multiple of $1/v_6$ moves the phase of speed $v_j$ through an equally spaced orbit of size $v_6/\gcd(v_6,v_j)$. Choose an index $j\lt6$ maximizing this size $m$. By translation and simultaneous negation take $0\le s_j\le1/(2m)$. All other four phases are unrestricted.

Choose a power of two $B$ with $4\le B\le2m$, capped at 64, and cover the distinguished phase by $[0,1/B]$. Start the other phases in the $4^4$ boxes of side $1/4$. At subdivision $d$ the ordinary phases have cell width $1/d$ and the distinguished one has width $`1/\max(d,B)`$. Split each ordinary cell in half on doubling $d$, splitting the distinguished cell too when $d\ge B$.

Test times $1697j/4093$, $0\le j\lt4093$. The condition for a phase interval $[k/d,(k+1)/d]$ is

```math
 \left\|v_i t+\frac{2k+1}{2d}\right\|>\frac17+\frac1{2d}.
```

Use the appropriate denominator for the distinguished phase and require only $`\|v_6t\|>1/7`$ for the fixed phase. A time passing all six tests works for the entire closed box by the Lipschitz inequality. The program stores the tests as bit sets and uses intersection to find a common time. If no time is found it subdivides. No conclusion is drawn from missing a time on a finite grid. At the deepest allowed subdivision any uncertified box makes the verification fail.

## 6. Results of the reduction

The following are the counts from [the integer verifier](check_six.cpp). At ranks three and four, the prefix counts include repeated keys. Only distinct keys requiring further work are counted as extended. The squared row bounds include all generated shells.

| Rank | Prefixes checked | Extended | Largest squared row bound |
| --- | ---: | ---: | ---: |
| 1 | 29 | 24 | 17 |
| 2 | 8,865 | 2,427 | 32 |
| 3 | 1,320,038 | 18,660 | 47 |
| 4 | 7,201,496 | 26,541 | 49 |

The last enumeration gives 471,528 distinct speed tuples above sum 90. The gcd filter covers 137,888 and the ratio filter covers 3,806 more. The direct phase checks certify all 329,834 remaining tuples. The largest subdivision needed is 32. Thus every possible tuple above the published bound is excluded by strict goodness for every real shift. Section 1 and the [optimal-shift proof](SIX-PHASES.md) complete the theorem.

[Sources, integer bounds and verification](SIX-AUDIT.md) · [General minimizer theorem](MINIMIZERS.md)
