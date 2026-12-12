# Approaching the exponent three fifths

**Partial theorem (candidate).** For every fixed $a\lt 3/5$ there are $c_a>0$ and graphs of every sufficiently large order $n$ with

```math
 \alpha(G)\ge c_a n,\qquad h(G)\ge c_a n^a.
```

Here $h$ hits all **maximum-cardinality** independent sets. The density can depend on $a$. This leaves [the original sublinearity conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1631) open.

We use the graph rules and accounting in [the three-layer construction](proof.md). The new step is a reduced set of polynomial arguments per group. We distribute them evenly over the groups, then randomize which group pays for which missing unit. The argument permits a layer to have more groups than the number of deletions needed to disable one group.

## 1. Bottom packing

It suffices to treat $0.55\lt a\lt 0.6$. All exponents are exact, with positive sizes rounded up except for $H=\lfloor N^a\rfloor$. Put

```math
 \eta=(3-5a)/100,\qquad d=(1-a)/2-6\eta,\qquad
 g=a+3\eta,\qquad r=1-g-\eta,\qquad u=a-d+\eta.
```

In the [two-label packing lemma](packing.md) use $D=N^d$, $G=N^g$, $R=N^r$ and $U=N^u$. The same conclusion holds with group size bound $N^{1+d-g+\eta}$ and symbol support bound $N^{d+2\eta}$. To check this, the corresponding means have exponents $1+d-g$ and $d+\eta$. The point multiplicity bound follows from $1+g+11(d-g)<0$ as before. The exponents for the three probabilities of badness from the exposure and the probability of repeating a symbol are, respectively,

```math
 a-g,\qquad a+d+2\eta+d-g-r,\qquad
 1+d-g-2r,\qquad u+d-g-r.
```

All are negative. In particular the second equals $-9\eta$. Finally $u+d=a+\eta>a$, which makes the same union bound work. These are all the parameter conditions in the proof.

Use this packing for layer 1, with $D$ ordinary representatives per variant and one active representative per variant. As before, forbid all groups with any pin and request all data units with any pin. The remaining requests, including first-layer ordinary units with at least $D$ pins, number at most $U+H/D$.

## 2. Layers and budget

Put $d_1=d$. For $i\ge2$, while $d_{i-1}\le a$, set

```math
 s_i=a-d_{i-1}+2\eta,\qquad \beta_i=s_i+\eta,\qquad
 d_i=d_{i-1}+\frac{d_{i-1}-(2a-1)}2.
```

Include layer $i$ with $m_i=\lceil N^{s_i}\rceil$ groups and $L_i=\lceil N^{d_i}\rceil$ representatives per ordinary or circuit label per variant. The initial difference $d_1-(2a-1)=44\eta$ grows by a factor of $3/2$ per step, so this stops at a constant number of layers with final $L_i>H$. In particular

```math
 2s_i+\eta+d_i
 = 1-\frac{d_{i-1}-(2a-1)}2+5\eta
 \le 1-17\eta. \tag{1}
```

Layer 2 targets data or first-layer units, using a sorted list and the gap witnesses of [Section 3](proof.md#3-certificates-and-sharing-information). Each later layer targets only ordinary units of the immediately preceding layer. Use a separate sorted list per layer. No other pair of layers has intersecting target universes. Give every layer from 2 onward the same number $k=\lceil 3/\eta\rceil$ of tests. Use the original two bottom tests. There are $2k$ data variants per unit and at most $k^2$ variants per other label. All the slot and path rules apply unchanged, including when several units of one group become unavailable.

Only the label counts change. For layer 1 they are at most a constant times

```math
 N^r+N^{(1+d-g+\eta)/2}+N^{s_2}+N^d
```

per slot. Adding $g$ to each exponent gives a number below 1. In particular $g+s_2=2a-d+5\eta=1-39\eta$. This term pays for the first-layer gap witnesses. Thus layer 1 has $o(N)$ vertices.

For each layer $i\ge2$ use a prime $p$ between $N^{\beta_i}$ and $3N^{\beta_i}$. For this section abbreviate $m=m_i$ and $L=L_i$. In each group $b$ restrict the allowed arguments of **every** polynomial test to a set $Z_b$ of size

```math
 w=\min(L,p).
```

List the field cyclically and use $m$ successive segments of length $w$, continuing from one group to the next. Each field element occurs in at most $\lceil mw/p\rceil$ groups. The test slot in group $b$ has labels $(z,v)$ with $z\in Z_b$ and $v\in\mathbf F_p$, with $\lceil4L/w\rceil$ representatives per variant. This uses $O(pL)$ vertices per test. The circuit gates and sorted list still use $`O(mL\mathop{\mathrm{polylog}}N)`$ vertices per group. By (1) all $m$ groups together have $o(N)$ vertices. As in the three-layer proof these counts hold in sequence, so the target universes have at most $2N$ units and can use a fixed $O(\log N)$ bits. Their identifiers give polynomials of degree at most $C_a=\lceil 2/\eta\rceil$ by base-$`p`$ expansion.

The accounting upper bound is unchanged. The argument that all unrequested units can retain a free value needs an additional estimate, given next.

## 3. The estimate for balanced argument sets

Fix any pins and any list of $t$ distinct desired targets in this layer. Take only groups with fewer than $L$ pins and suppose there are $m'\ge m/2$ of them, with $t\le m'$. Assign the targets by a uniform random injection into these groups. All the sorted-list certificates can be filled for every injection. The target order need not agree with the group order.

For each group used, for each of the $k$ tests independently choose a uniform argument in $Z_b$ still admitting the prescribed label in every variant. At least $3w/4$ arguments remain, by the pin count. This works for every fixed assignment.

Fix an eligible unit $y$ outside the list. For any listed $x$ and available group $b$ set

```math
 A_{xb}=\frac{4}{3w}|\{z\in Z_b:P_x(z)=P_y(z)\}|.
```

This bounds the marking probability for $y$ in any one test of $x$ when assigned to $b$. It applies after the pins have been taken into account, since the denominator only uses the guaranteed lower bound for the number of choices. The root bound and the balanced arguments give

```math
 \max_{x,b} A_{xb}\le \frac{4C_a}{3w},\qquad
 \max_x \frac{1}{m'}\sum_b A_{xb}
 \le C'_a\left(\frac{1}{p}+\frac{1}{mw}\right).
```

Write $\pi$ for the injection and $S=\sum_x A_{x,\pi(x)}$. Conditional on $\pi$, independence between tests gives probability at most $S^k$ that $y$ has no free value. We claim

```math
 \mathbb E S^k
 \le C''_{a,k}\left(\frac{m}{p}+\frac{1}{w}\right)^k.
```

Expand $S^k$ and group terms according to the number $j$ of distinct targets in the term. There are at most $k^k m^j$ ordered tuples of this kind. Bound the repeated $k-j$ factors by $4C_a/(3w)$. For the $j$ remaining factors, distinct targets receive distinct uniform positions without replacement. Dropping the requirement that the positions be different in the numerator only increases the sum of products. The denominator is $m'(m'-1)\cdots(m'-j+1)$, which is at least $(m')^j/2$ for large $N$ since $k$ is fixed. Thus each expected product of the remaining factors is at most twice the $`j`$th power of the row-average bound. Summing over $j$ proves the claim, also trivial for the empty list.

Here $m/p=O(N^{-\eta})$ and $w\ge N^\eta$. A union bound over the at most $2N$ units gives failure probability $O_{a,k}(N^{1-\eta k})=o(1)$. This supplies a working assignment and test choices for **each** input. No probability over the pins is used.

## 4. Finishing the construction

In layer 2 there are at most $U+H/D=o(m_2)$ requests. Each later layer $i$ receives exactly the requests for ordinary units with at least $L_{i-1}$ pins, numbering at most $H/L_{i-1}=o(m_i)$. Exclude groups with at least $L_i$ pins from full use in their layer. There are at most $H/L_i=o(m_i)$ such groups. This verifies the room required in Section 3. The last layer cannot have a damaged unit.

Use the assignments from Section 3 and complete the first layer's gap witnesses. Every requested unit in a group belongs to a group excluded from full use. Use free variants on the surviving units and incident path vertices, whose prescribed labels all have surviving representatives. As in [the original accounting](proof.md#1-units-groups-and-the-accounting-rule), every full group pays for exactly one omitted unit. Consequently the number of vertices chosen is the original independence number, for all sets of at most $H$ pins.

The total order is $2kN+o(N)$ and the independence number is at least $N$. For every sufficiently large $n$ use $N=\lfloor n/(2k+1)\rfloor$ and pad by a completely joined clique. This proves the partial theorem. $\square$
