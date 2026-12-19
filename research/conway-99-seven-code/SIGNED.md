# Signed words in the kernel over seven elements

[Setup and short-word result](README.md) · [Sources](SOURCES.md) · [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352)

**12 December 2026.** Suppose $A$ is the adjacency matrix of a Conway graph. Write $`S=I+2A-J`$, $`C=\mathop{\mathrm{im}} S`$ and $`K=\ker S`$ over $`\mathbb F_7`$. Put

```math
K_0=K\cap\mathbf1^\perp=\ker(A+4I).
```

The last equality follows by summing the equations, since $`18\ne0`$ modulo seven. We prove that the only words of $K$ with one zero and 98 entries equal to $`\pm1`$ are the 99 columns of $S$ and their negatives. The argument uses the two integral representatives of the exceptional symbol and a short table of integers.

## Binary words

For any integral lift $t$ of a word in $K$, put $`s=\sum_i t_i`$. The projections $p,q$ to the negative and positive restricted eigenspaces are

```math
p=\frac{3t-At+(s/9)\mathbf1}{7},\qquad
q=\frac{4t+At-(2s/11)\mathbf1}{7}.
```

The equation $`At\equiv 3t+4s\mathbf1`$ implies that the coordinates of $p$ have a common fractional part $`a=\{4s/9\}`$ and those of $q$ a common fractional part $`b=\{6s/11\}`$. Both vectors have mean zero. A mean-zero vector of length 99 with common fractional part $a$ has square at least $`99a(1-a)`$, by summing $`(x-a)(x-a+1)\ge0`$ over its coordinates $x$.

Suppose $t$ is binary. Write $`f(u)=u(1-u)`$. Since $`p+q=t-(s/99)\mathbf1`$ has common fractional part $`\{a+b\}`$, its square is exactly $`99f(\{a+b\})`$. By orthogonality,

```math
f(\{a+b\})\ge f(a)+f(b).
```

The right side minus the left side is $`2ab`$ for $`a+b\le1`$ and $`2(1-a)(1-b)`$ otherwise. Equality is necessary, and one of the fractions vanishes. Its projection has square zero.

Thus every nonconstant binary word of $K$ gives an equitable partition. The two possible equations are

```math
At=3t+(s/9)\mathbf1
\quad\text{or}\quad
At=-4t+(2s/11)\mathbf1 .
```

Conversely either equation places the word in $K$. Every nonempty support meets the neighborhood of every exterior point. Within $`K_0`$ the sum is divisible by seven, so only weights 63 and 77 are possible besides zero, recovering [Djematene's note 178](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/178_MOTS_BINAIRES_CODE7.md).

A related fact holds for equal-size subsets with the same syndrome under $S$. Take $t$ to be the difference of their indicators. Here $s=0$, so $p,q$ are integral. Since $`p_i+q_i\in\{0,1,-1\}`$, we have $`p_iq_i\le0`$ everywhere. Orthogonality forces disjoint supports. In particular the two exchanges represented by $p$ and $q$ can be made separately, preserving the size and the syndrome.

## One exceptional position

Now suppose a word of $K$ has all entries binary except at $i$. Other pairs of symbols reduce to this case by scaling and translation, since $`\mathbf1\in K`$. After complementing if necessary write

```math
w=g e_i+\mathbf1_D,\qquad g\in\{2,3,4\},\qquad i\notin D .
```

When $g=4$ use the complement to take $`k=|D|\le49`$, since $`1-4\equiv4`$. Then the only possibility is $`D=N(i)`$. For $g=2$ or 3 the displayed lift always has at most one nonzero restricted projection.

Here is the short arithmetic proof. We also use the representative $g=-3$ for $g=4$. Write $`m=k+g`$ and choose $`0\le a\lt9`$, $`0\le b\lt11`$ by $`a\equiv5m\pmod9`$ and $`b\equiv5m\pmod{11}`$. Applying the preceding projection formulas to $w$ gives integral vectors

```math
U=p+(a/9)\mathbf1,\qquad V=q+(b/11)\mathbf1 .
```

They satisfy

```math
AU=-4U+2a\mathbf1,\qquad AV=3V+b\mathbf1,\qquad
U+V=w+h\mathbf1,\qquad h=(11a+9b-m)/99 .
```

The two sums are $`11a,9b`$ and $`U^\mathsf T V=ab`$. Put $`f(z)=z(z-1)/2`$. Expanding the square gives the exact budget

```math
d=\sum_j(f(U_j)+f(V_j))=f(g)+mh+99f(h)-ab .
```

For these ranges $`d\le f(g)\le6`$. Indeed $h$ is $`-1,0,1`$, with $h=-1$ possible only for $`m\ge99`$. At $h=1$ the right side is $`f(g)-(9-a)(11-b)`$. Set $`x=U_i`$, $`y=g+h-x=V_i`$ and $`L(s)=\max(0,-s,s-14)`$. The sum of $f$ on fourteen integers of sum $s$ is at least $`L(s)`$, since $`f(z)\ge\max(0,-z,z-1)`$ for integral $z$. Thus

```math
f(x)+f(y)+L(2a-4x)+L(3y+b)\le d.
```

The following small table is obtained by substitution, with [the arithmetic check here](check_lifts.py). For $g=2,3$ it reports only cases with $`ab\ne0`$. For $g=4$ it reports all cases after applying the same inequality with $g=-3$. In that second test $x$ changes to $`x-3-[a=8]`$, by the projection formula for $`w-7e_i`$.

| Exceptional entry | Range of $k$ | Tested $x$ | Remaining tuples $`(k,a,b,x)`$ |
| --- | --- | --- | --- |
| 2 | 0 to 98 | −3 to 4 | none for nonzero $ab$ |
| 3 | 0 to 98 | −3 to 4 | $`(28,2,1,1)`$ for nonzero $ab$ |
| 4 | 0 to 49 | −3 to 4 | $`(14,0,2,0)`$ and $`(49,4,1,2)`$ |

For $g=2,3$, if $ab=0$ the corresponding mean-zero integral projection has square at most $`2d\le6`$. It vanishes by the [integral short-vector bound](PROFILES.md#interpreting-small-supports).

Both remaining tuples with $b=1$ exhaust their budgets at $i$, with $`V_i=2`$. Then $V$ has seven other units, all adjacent to $i$ by its equation. Each needs neighbor sum four, whereas the center and at most one mate contribute at most three. This excludes both. In the tuple $`(14,0,2,0)`$, the full budget six occurs at $`V_i=4`$, so $U=0$ and the fourteen units of $V$ are exactly the neighbors of $i$.

## One zero and 98 signs

If $t$ has just one zero and otherwise signs, apply the case $g=4$ to $`(\mathbf1-t)/2`$ modulo seven. This proves that in the **whole kernel** $K$ the only such words are the columns of $S$ and their negatives. They do occur since $`C\subseteq K`$.

Equivalently, after fixing any $i$, the 98 vectors $`S_{ij}Se_j`$ for $`j\ne i`$ form a minimal zero-sum sequence over seven elements. Their sum vanishes by $`S^2=0`$ in this field. Any proper nonempty zero subsum would let us flip the corresponding signs of $`Se_i`$ and obtain a forbidden third word.

## Consequences for inclusions and symmetry

Every linear space $`W`$ with $`C\subseteq W\subseteq K`$ has exactly these signed words. In particular any self-orthogonal extension of $C$ determines the labeled graph. Choose the sign giving fourteen positive entries in each column.

More generally, let $`C'`$ come from a second graph and suppose a monomial map sends $C$ into a self-orthogonal extension of $`C'`$. After relabeling, the map is diagonal. The squares of its diagonal entries are equal since they are perpendicular to all column squares $`\mathbf1-e_i`$, spanning $`\mathbf1^\perp`$. Remove a global scalar to obtain a sign matrix $D$. By the signed-word theorem, $`DS=S'D'`$ for another diagonal sign matrix $`D'`$. Symmetry and nonzero off-diagonal entries force $`D'=\pm D`$. Now $`S'=\pm DSD`$, and $`S'\mathbf1=-70\mathbf1`$. The restricted eigenvalues of $S$ are $`\pm7`$. Hence the sign is positive and $`D\mathbf1`$ is constant. The graphs agree after the relabeling.

This is a restriction on possible codes. It does not establish existence or nonexistence of the graph.
