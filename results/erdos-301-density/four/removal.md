# Removal for at most three pair marks

[Statement and consequences](README.md) · [The opposite direction](packing.md) · [Checks](check_four.py)

We study a relation of distinct positive integers in $[1,N]$,

```math
 \frac1{n_0}=\frac1{n_1}+\frac1{n_2}+\frac1{n_3}.
 \tag{1}
```

For a prime power mark the positions whose denominators it divides. A split is a nonempty proper mark. The graph above $P$ has the four positions as vertices and an edge for each distinct mark of size two from a prime above $P$. Complementary pairs count separately.

**Theorem.** Fix $P$ and $`\varepsilon>0`$. There exists $Y$ such that, for every $N$, deleting at most $`\varepsilon N`$ integers meets every relation (1) with at most three edges above $P$ and some split from a prime above $Y$.

We use the [common-position proof](../crossing/common.md) for stars, the [tree proof](../tree-removal.md) for compatible splits and the elementary counting estimates there. With at most two edges the graph lies in one of those classes. With three, the additional shapes are a triangle and a path. We need a logarithmic saving even for a path, for which the margin below is less than $0.06$.

## 1. Coordinates and estimates

As in the common-position proof, at arbitrarily small cost restrict to $`n_i\ge\eta N`$, remove multiples of $p^2$ for $p>R$ with sufficiently large fixed $R\ge P$, and bound the $R$-smooth part of each number by a constant. It suffices to handle the graphs above $R$, which can only have lost edges. Divide by the collective gcd $g$, and fix the $R$-smooth parts $b_i$ of the quotients. Relabel the positions as convenient and write $c_i$ for $`\mathop{\mathrm{lcm}}_j(b_j)/b_i`$ with the sign of the corresponding term in (1) moved to one side. Thus one sign differs from the other three. No proper nonempty subsum vanishes.

A prime above $R$ in a quotient occurs at least twice, by clearing with the lcm and reducing modulo the prime. Write $x_e$ for the product of the primes with pair mark $e$, and $u_j$ for the product with the three-position mark omitting $j$. These factors are pairwise coprime. Empty products are one. The equations are

```math
 n_i=g b_i\prod_{e\ni i}x_e\prod_{j\ne i}u_j,
 \qquad
 Y_i=c_i u_i\prod_{e\not\ni i}x_e,\qquad
 \sum_i Y_i=0.
 \tag{2}
```

The absolute values of the $Y_i$ are comparable, with constants fixed throughout the proof.

Here are details of the counting convention we use in both shapes. We specify a list of independent size parameters $v$, including $g$. Take $H$ dyadic with

```math
 H\le\max_{v\ne g}\log v\lt 2H.
```

The omitted factors will all be at most $`\exp(O(H))`$. Hence a split above $Y$ forces $H$ to tend to infinity with $Y$. We prove an upper bound of $NH^{-1/30}$ tuples for each sufficiently large $H$ after the following regularity deletion. This suffices by summing the dyadic tail and deleting a member of each remaining tuple.

Use [the prime-factor estimate](../tree-removal.md#3-two-elementary-estimates) to arrange, at arbitrarily small further cost,

```math
 \Omega(n;x)=\log(1+\log x)
  +O\big(K+(\log(1+\log x))^{7/8}\big),\qquad 1\le x\le N,
 \tag{3}
```

where $K$ is fixed and the prime factors up to $x$ are counted with multiplicity. Group each parameter by the dyadic size of $`\min(H,1+\log v)`$. As in [the box argument](../crossing/common.md#2-logarithmic-scales-and-the-number-of-boxes), there are $H^{o(1)}$ groups. If the estimate fails, take a largest group on a failing sequence and a subsequence with fixed exponents

```math
 a_v=\lim\frac{\log\min(H,1+\log v)}{\log H}.
```

This limiting notation is uniform within the group. For $0\lt s\lt1$ away from those exponents call $v$ active when $a_v>s$. At least one parameter other than $g$ is active. Divide the parameters further into boxes $[V,2V)$ with $V$ a power of two. Retain only boxes containing a valid tuple. A parameter has $`O(H^{a_v+o(1)})`$ possible boxes, using $`\log g=\log N+O(H)`$ when capped.

The size relations below give a fixed matrix of linear constraints on the logarithms with errors $O(1)$ and right sides determined by $N$. If $m$ parameters are active at $s$ and their columns have rank $d$, the box count is at most

```math
 H^{\int_0^1 (m-d)\,ds+o(1)}.
 \tag{4}
```

Indeed select independent columns in decreasing exponent order, retaining exactly $d$ active columns at each level. The remaining columns can be chosen freely. Linear independence leaves boundedly many possibilities on the selected columns.

Give each position a weight $0<z_i(s)\le1$, piecewise constant between successive exponents. A factor $v$ on a set of positions $M$ has weight $`q_v(s)=\prod_{i\in M} z_i(s)`$, including $g$ on all positions. A prime $`R\lt p\le e^H`$ carries this weight at $`s=\log\log p/\log H`$, other primes weight one. Multiply over prime factors with multiplicity. By (3) the total weight of each retained tuple is

```math
 H^{\int_0^1\sum_i\log z_i(s)\,ds+o(1)}.
 \tag{5}
```

We use the [one-variable sieve](../crossing/common.md#3-weights-and-the-linear-form-at-rank-one) also for three linear forms. If a variable ranges over an interval of length $L$ with positive exponent $a$ (defined as for $v$), sieve at most three integral linear forms in it with nonzero leading coefficients and pairwise nonzero determinants, all these integers bounded by $`\exp(O(H))`$. For each form of weight $q$ this multiplies the upper bound $O(L)$ for the count by

```math
 H^{\int_0^a(q-1)\,ds+o(1)}.
 \tag{6}
```

Only primes with distinct simple roots are needed. The omitted divisors of the coefficients and determinants have reciprocal sum $o(\log H)$ by splitting at $H^2$. Truncate at primes up to $`\exp(\min(H,\log L)/(\log H)^2)`$ and even inclusion-exclusion order just above $100\log H$. The floor error is $L^{o(1)}$ by the Chinese remainder theorem and the product tail is at most $`\sum_{j>100\log H}(3\log H+O(1))^j/j!\ll H^{-20}`$. The prime reciprocal sum gives (6). This upper bound permits enlarging a range and ignoring divisibility conditions. At zeros of the forms use the truncated divisibility weights, since such points are never desired tuples. At zero exponent use the trivial count. For a single variable such as $g$ the form is the variable itself, with leading coefficient one.

In each shape the weighted count per box will be $O(N)$ times (6) for **each** factor in (2), including the omitted factors whose exponents follow from comparability. Thus after (4) and (5) the exponent relative to $N$ is bounded by the integral of

```math
 \sum_{\text{active factors }v} q_v - d - b -\sum_i\log z_i ,
 \tag{7}
```

up to $o(1)$. Here $b$ counts the active omitted factors, since only the $m$ active size parameters contributed to (4). We verify the bound and the negativity of (7) separately.

## 2. Triangle

Use positions $0,1,2,3$ with vertex $0$ isolated. Write $x_i$ for the pair factor on the triangle opposite $i$, $X=x_1x_2x_3$, and order them so $x_3$ is largest. Then

```math
 c_0 X u_0+\sum_{i=1}^3 c_i x_i u_i=0,\qquad
 u_i\asymp u_0 X/x_i\quad (1\le i\le3).
 \tag{8}
```

Use parameters $g,u_0,x_1,x_2,x_3$. The one size constraint is $`g u_0^3 X^2\asymp N`$, so $d=1$. The omitted factors are $u_1,u_2,u_3$.

Fix the parameters and $u_3$. The congruence in (8) modulo $x_1$ fixes $u_2$ in one class, since $`\gcd(c_2 x_2,x_1)=1`$. Put $u_2=r+x_1 t$ in that class. The variable $t$ ranges in an interval of length $O(u_0 x_3)$, which we can enlarge to comparable length. Both $u_2$ and $c_1 u_1$ are integral linear forms in $t$ with that full exponent one. Their determinant is nonzero because $`c_0 X u_0+c_3 x_3 u_3\ne0`$. The fixed coefficient $c_1$ has no primes above $R$. Apply (6) to these two forms, then separately to $u_3$ over a range of size comparable to $u_0 x_1 x_2$, then to all parameters. All the length bounds are uniform on the parameter box. Their product, up to constant factors, is

```math
 (g u_0 X)(u_0 x_1 x_2)(u_0 x_3)=g u_0^3 X^2\asymp N .
```

If all three omitted factors are active, give position $0$ weight one and the other three weight $t=9/20$. Adding even the inactive factors to the positive sum in (7) gives an upper bound

```math
 6t^2+2t^3-4-3\log t\lt -1/20 .
```

Otherwise only $x_3$ and possibly $g$ are active among the parameters, by (8) and the ordering. The two active omitted factors are $u_1,u_2$. With the same positions weighted at $t=3/5$ the bound is

```math
 3t^2+t^3-3-3\log t\lt -1/20 .
 \tag{9}
```

## 3. Path

Label the path $A,B,C,D$ in order and put $x=x_{AB}$, $y=x_{BC}$, $z=x_{CD}$. Write $u=u_A$, $v=u_D$. Equation (2) becomes

```math
 z(c_A y u+c_B u_B)+x(c_C u_C+c_D y v)=0 .
```

Since $x,z$ are coprime the two brackets are $xw,-zw$ respectively for some nonzero integer $w$. Comparability gives

```math
 u_B\asymp yu,\quad u_C\asymp yv,\quad zu\asymp xv,\qquad
 1\le |w|\ll yu/x\asymp yv/z.
 \tag{10}
```

Use parameters $g,x,y,z,u,v$. There are two size constraints,

```math
 g x y^2 u v^2\asymp N,\qquad zu\asymp xv .
 \tag{11}
```

The omitted factors are $u_B,u_C$. In a box take the full allowed range for $w$ from (10) using box endpoints, excluding zero. Its length bound times the product of the parameter sizes is $`O(g x y z u v\cdot yu/x)=O(N)`$ by (11).

For each fixed $w$ we need the weights on the two forms

```math
 c_B u_B=xw-c_Ayu,\qquad c_C u_C=-zw-c_Dyv .
 \tag{12}
```

When $a_u\ge a_y$ sieve $u$ together with the first form, for fixed other parameters. The constant term is nonzero and the exponent is exactly $a_{u_B}$. When $a_v\ge a_y$ do the corresponding step with $v$ and the second form. Next sieve $y$ together with any forms still needed. These have exponent $a_y$ and nonzero constant terms. If both remain, their determinant is nonzero because $`c_Azu+c_Dxv\ne0`$, by the nonvanishing of $Y_A+Y_D$. In that case a choice of the other parameters giving zero determinant can be discarded before sieving $y$. The remaining independent variables are handled singly. All coefficients and determinants used are of size $`\exp(O(H))`$. This establishes (7) here too.

If any of $x,z,u,v$ is active then $d=2$. Indeed (11) forces a term on each side of $zu\asymp xv$ to be active. The second constraint row has opposite signs on those two terms, and the first has nonnegative coefficients, strictly positive on the $x,v$ side. Otherwise $d=1$ and only $y$ and possibly $g$ are active among the parameters.

* When $d=2$ and both omitted factors are active, give $A,D$ weight $a=4/5$ and $B,C$ weight $t=3/8$. Even including every factor, (7) is at most
  $`2at+t^2+2at^2+2a^2t+a^2t^2-4-2\log(at)\lt-1/20`$.
* When $d=1$, the active factors are $y,u_B,u_C$ and possibly $g$. Give $A,B,C$ weight $3/5$ and $D$ weight one. This gives (9).
* If $u_B$ is inactive, so are $y,u$ and hence $x$ by (10). Consequently $z,v$ are active and $u_C$ is active. The active factors are $z,u_D,u_C$ and possibly $g$. Give $A,C,D$ weight $3/5$ and $B$ weight one. Again (9) applies. Reversal handles an inactive $u_C$.

All bounds are strictly below $-1/20$, contradicting failure of the desired $-1/30$ exponent after including the $H^{o(1)}$ group count. This proves uniform removal.
