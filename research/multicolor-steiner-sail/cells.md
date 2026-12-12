# Sails or all binary patterns on two colors

Give each pair of points of a Steiner triple system the color of its unique block. A sail is counted by its transversal block and its exterior center. The three spokes are then forced.

**Theorem.** Fix positive integers $t,d$. There is $\delta>0$ such that in every block coloring by $t$ colors of every sufficiently large Steiner triple system of order $n$, at least one of the following holds.

1. There are at least $\delta n^3$ monochromatic sails.
2. For some two distinct colors red and blue, there are at least $\delta n^{d+2^d}$ choices of distinct points
   $`u_1,\ldots,u_d,(w_S)_{S\subseteq[d]}`$
   such that $u_i w_S$ is red when $i\in S$ and blue otherwise.

There are no requirements within the two sides of the array. For any fixed $b>0$, we can require the array to lie inside **any prescribed** set of at least $bn$ points, with $\delta$ depending also on $b$. The two colors can depend on that set.

Consequently, if all but at most one color have neighborhood families of bounded VC dimension, the first conclusion holds. Indeed the neighborhoods in **each** of the two colors in the array shatter the same $d$ points, meaning their intersections with those points realize all subsets. Take $d$ larger than the bound. More generally it suffices to forbid one fixed finite red-blue bipartite pattern for each pair of colors. Repeated columns can be separated using extra rows, so a sufficiently tall array contains every such pattern.

We prove a version for the [matching formulation](matchings.md). The key is to choose the error in a nearly monochromatic rectangle as a function of the size of the rectangle eventually obtained. A fixed small absolute error would not suffice for the iteration.

## Splitting columns or reducing the palette

Let the pairs of an $n$-element set be colored. Write $h=d+2^d$ and let $P(Y)$ be the maximum number of labelled arrays in $Y$ for any fixed ordered pair of distinct colors, with maximum zero for an empty choice.

Fix $0<b\le1$, a nondecreasing positive function $f$ on $(0,1]$, and a set $I$ of $r\ge1$ allowed colors. Suppose $X,W$ are disjoint sets, each of size at least $bn$. There exists $\kappa=\kappa_r(b,f)>0$ such that either

- $P(X\cup W)\ge\kappa n^h$, or
- for some $a\in[\kappa,1]$ and $c\in I$, there are sets $A\subseteq X$, $B\subseteq W$, each of size at least $an$, with at most $f(a)n^2$ edges across them in $`I\setminus\{c\}`$.

This assertion ignores edges of colors outside $I$. We give the recursion explicitly, keeping $\kappa$ nondecreasing in $b$ and in $f$ under pointwise comparison.

For $r=1$ take $\kappa=b$. Otherwise fix two colors in $I$, red and blue. Start with the one cell $W$ and $q_0=b$. At level $i$, for $0\le i\lt d$, there are $2^i$ disjoint cells of columns, each of size at least $q_i n$, corresponding to all red-blue patterns on the rows already chosen. Define
```math
 b_i=\min(q_i,b/2^{i+2}),\qquad
 k_i=\kappa_{r-1}(b_i,f/2),\qquad
 q_{i+1}=\min(q_i/3,f(k_i)/2).
```
A row in $X$ is good if in every cell it sees at least $q_{i+1}n$ columns in each of red and blue. A good row extends the sequence by retaining these red and blue subcells, discarding any other columns. No earlier row can be good again.

If some sequence reached this way has fewer than $bn/2$ good extensions, at least $bn/2$ rows fail. Assign one failing cell and color to each such row. There are $`2^{i+1}`$ possibilities, so at least $`bn/2^{i+2}\ge b_i n`$ rows fail on the same cell and the same color, say $e$. The edges of color $e$ between these rows and this cell number at most $q_{i+1} n^2$. Apply the induction hypothesis there with $`I\setminus\{e\}`$ and error function $f/2$. In the rectangle outcome $a\ge k_i$, so even after adding back color $e$ the error is at most
```math
 \big(f(a)/2+q_{i+1}\big)n^2 \le f(a)n^2.
```
Otherwise there are at least $(bn/2)^d$ choices of successive rows and then at least $(q_d n)^{2^d}$ ways to choose one column in each final cell. All the choices counted give different labelled arrays for the two fixed colors. Thus we may take
```math
 \kappa_r(b,f)=\min\big((b/2)^d q_d^{2^d},k_0,\ldots,k_{d-1}\big).
```
All operations preserve the asserted monotonicity, completing the induction.

## One matching removes the last color of the rectangle

Suppose the pairs are partitioned into at most $Cn$ monochromatic matchings, with $C\ge1$ fixed. A violation consists of a matching, one edge of it and a third vertex among its endpoints that forms a monochromatic triangle with that edge. Let $V$ count these violations. We allow the matching sizes to vary arbitrarily.

For $Y$ of size at least $bn$, let $E_I(Y)$ count its unordered pairs colored outside $I$. We claim that for every $s=|I|$ there is $\lambda_s(b)>0$, nondecreasing in $b$ and depending also on $d,C$, such that
```math
 D_I(Y)=\frac{1}{n}+\frac{E_I(Y)}{n^2}+\frac{V}{n^3}
          +\frac{P(Y)}{n^h}\ \ge\ \lambda_s(b).
```

For $s=0$ take $\lambda_0(b)=b^2/2$, using $E_I(Y)=\binom{|Y|}{2}$. For $s\ge1$ put
```math
 f(a)=\frac14\lambda_{s-1}\left(\frac{a^2}{4C}\right),\qquad
 \kappa=\kappa_s(b/3,f),\qquad
 \lambda_s(b)=\frac{\kappa^2}{24}\lambda_{s-1}\left(\frac{\kappa^2}{4C}\right).
```
These numbers are positive, nondecreasing in $b$ and at most one. In particular $\lambda_s(b)\le\kappa^2/24$ and $\kappa\le b/3$.

Suppose $D=D_I(Y)\lt\lambda_s(b)$. There are at least three points in $Y$ by the term $1/n$. Split $Y$ as evenly as possible into $X,W$ and apply the preceding lemma. Its array outcome is impossible since $D\lt\kappa$. In the resulting rectangle the number of edges of color $c$ is at least
```math
 (a^2-f(a)-D)n^2\ge a^2 n^2/2.
```
Here $\lambda_j(x)\le x$ for every $j$, directly from the recursion, so $f(a)\le a^2/(16C)$.

At least $a^2 n/4$ matchings each contain at least $a^2 n/(4C)$ such edges. Indeed smaller contributions together account for at most $a^2n^2/4$ edges and any one matching contributes at most $n$. Choose one of the large contributors having at most $4V/(a^2 n)$ violations. Write its crossing edges as $x_i y_i$ with $x_i\in A$ and $y_i\in B$. Put $Y'$ equal to the set of the $x_i$.

For each edge $x_i x_j$ of color $c$ with $i\lt j$, inspect $x_i y_j$.

- If its color differs from $c$, charge the edge to that missing pair of the rectangle.
- Otherwise $x_i$ witnesses a violation for $x_j y_j$ in the chosen matching.

Both charges are injective within their respective types. Thus, writing $`J=I\setminus\{c\}`$, we have
```math
 E_J(Y')\le E_I(Y)+\big(f(a)+D\big)n^2+\frac{4V}{a^2 n}.
```
Since $P(Y')\le P(Y)$, this gives
```math
 D_J(Y')\le f(a)+6D/a^2
 \le \tfrac12\lambda_{s-1}\left(\frac{a^2}{4C}\right).
```
This contradicts induction because $|Y'|\ge a^2 n/(4C)$. This proves the claim.

## Application and scope

Use the matching at each point $z$ for each color $c$ consisting of the opposite pairs of blocks of that color through $z$. These partition all pairs with $C=t$. The identity $V=3L$ holds for the number $L$ of monochromatic sails. In fact a violation on $xy$ with third vertex $p$ gives transversal $xyz$ and center $p$, since membership in the matching's endpoint set ensures that $pz$ has the required color. Pair uniqueness gives three distinct spokes, meeting each other only at $p$. Conversely each of the three choices of $z$ in the transversal of a sail yields one violation.

Taking the full palette and $1/n\le\lambda_t(b)/2$ gives the theorem with $\delta=\lambda_t(b)/8$. The matching argument itself also applies to admissible partitions, with $V=0$, and to partitions with $o(n^3)$ violations. In particular a linear-cost counterexample has all these arrays at positive density inside every set of fixed positive relative size.

## A power loss even if some pairs are missing

Here is a quantitative consequence for arbitrary matching labels. Fix $t,d$. A $t$-colored graph missing at most $n^{2-\eta}$ pairs, $0\lt\eta\le1$, that contains no such two-color array and has an admissible partition needs at least
```math
 \frac{n^{1+\eta/D_t}}{8\cdot 2^{1/D_t}}
```
matchings for sufficiently large $n$. We may take $\log D_t=O_t((d+1)^{t(t-1)/2})$. In particular, for $t\ge2$ an infinite sequence of sail-free systems would require shattering with two colors to depth at least a positive constant times $(\log\log n)^{2/(t(t-1))}$ on every sufficiently large order of the sequence.

To allow missing edges, count them in $E_I$ and leave them out of the matching partition and the array count. The rectangle argument ignores them. In the matching argument a missing pair $x_i y_j$ receives the same charge as a pair of the wrong color.

We verify the exponent. Write $x=b/(8C)$. If $g(z)\ge(z/(8C))^G$ on $(0,1]$ for some $G\ge1$, then
```math
 \begin{aligned}
 \kappa_r(b,g)&\ge x^{H_r(G)},\qquad H_1(G)=1,
 \\ H_r(G)&=2^{d+2}(d+2)\big(4(G+1)H_{r-1}(G+1)\big)^d\quad(r\ge2).
 \end{aligned}
```
Indeed $g/2$ satisfies the hypothesis with $G+1$. With $H=H_{r-1}(G+1)$, start with $T_0=d+2$ and take $T_{i+1}=4(G+1)H T_i$. The splitting recursion gives successively
```math
 q_i\ge x^{T_i},\qquad b_i\ge x^{T_i},\qquad
 k_i\ge x^{(T_i+1)H},\qquad q_{i+1}\ge x^{T_{i+1}}.
```
The bound on $`b_i`$ uses $`x^{T_i}\le (b/8)^{d+2}\le b/2^{i+2}`$ for $`0\le i\lt d`$. For the last inequality use $x\le1/8$ and $((T_i+1)H+1)G+1\le T_{i+1}$. Both terms of the final minimum are at least $x^{H_r(G)}$.

Take $D_0=2$. If $\lambda_{s-1}(b)\ge x^{D_{s-1}}$, set $D=D_{s-1}$, $H=H_s(2D+1)$ and $D_s=6H(D+1)$. Then
```math
 f(a)\ge\frac14\left(\frac{a^2}{32C^2}\right)^D
        \ge\left(\frac a{8C}\right)^{2D+1},
 \qquad \kappa_s(b/3,f)\ge x^{2H}.
```
The formula for $\lambda_s$ now gives $\lambda_s(b)\ge x^{(4H+2)(D+1)}\ge x^{D_s}$. Taking logarithms in the two recursions gives $\log H_r(G)=O_r((d+1)^{r-1}\log(G+2))$ and then the stated bound on $\log D_t$.

For $m$ matchings use $C=\max(1,m/n)$ and the full vertex set and palette. Our hypotheses give $(8C)^{-D_t}\le2n^{-\eta}$, which forces $C>1$ for fixed $`\eta>0`$ and sufficiently large $n$, proving the power loss. For a sail-free system take $C=t$ and no missing pairs. The absence of the array would imply $\log n\le D_t\log(8t)$, giving the asserted shattering depth by taking $d$ a sufficiently small constant times the displayed power of $\log\log n$.

## Scope

This gives a restricted positive answer to [Sárközy, Problem 1.3](https://real.mtak.hu/162638/1/98.pdf#page=2), following [Granath, Gyárfás, Hardee, Watson and Wu](https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf#page=3). The [sparse-sail constructions](large-modulus.md) make it important to allow the second alternative. We do not rule out an unrestricted sail-free coloring.

Written research argument, 12 December 2026, [issue 852](https://github.com/1337isnot1337/solved-conjectures/issues/852). Cinna Davis and GPT-6.3 Astra. No independent review or Lean verification claimed.
