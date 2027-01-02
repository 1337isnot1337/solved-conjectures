# Numerical multipliers of abelian planar difference sets

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the counting and rank bounds and assumes no published theorem.

**Partial results on the prime-power conjecture.** The number of distinct orders through $X$ that admit a noncyclic group of numerical multipliers is [bounded](noncyclic.md) by $X^{3/5+o(1)}$. If the Sylow 3-subgroup is noncyclic, [the bound improves](counting.md) to $O(X^{1/3}\log X)$. Every numerical multiplier group [has at most nine elements with cube one](rank.md). The point group may be any finite abelian group. The case of cyclic numerical multiplier groups remains open.

**Fixed subgroups.** [Niklas Miller’s Theorem 1](https://arxiv.org/pdf/2511.10231v1#page=2) excludes particular numerical multipliers even for general abelian difference sets. For example, on $`C_{p^e}\times H`$ with odd $`p`$, $`e\ge2`$ and the Sylow $`p`$-subgroup of $`H`$ of exponent below $`p^e`$, a multiplier of a nontrivial difference set cannot act by $`1+p^{e-1}`$ on the first factor and fix the second pointwise. That test concerns one action. The estimates here count orders of planar difference sets and bound the size of the multiplier subgroup killed by three.

**Different multiplier question.** [Kölsch](https://arxiv.org/abs/2612.07668) and [Feng, Kang, Kölsch, Schmidt and Xiang](https://arxiv.org/abs/2612.09665v2) give counterexamples to the general multiplier conjecture for abelian difference sets. Their parameters have a common prime divisor of the group order and the difference-set order. For the planar case here those orders are $`n^2+n+1`$ and $n$, which are coprime.

A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2495#issuecomment-7718495381) reviewed the argument on 15 December 2026. No external refereeing. The bounds were later [proved in Lean](FORMALIZATION.md).

[Proof and source audit](AUDIT.md) · [Arithmetic checks](AUDIT.md#author-checks) · [Research history](https://github.com/1337isnot1337/solved-conjectures/tree/598faa6ec1a759cda2b9e732f40e2c5ff917cb4c/research/abelian-planar-difference-sets)

## Three fixed subplanes for scalar multipliers of order three

[Issue 2441](https://github.com/1337isnot1337/solved-conjectures/issues/2441) tracks [ProofAtlas rank 487, v36 correction 5](https://www.proofatlas.ai/open-problems/#problem-omission-w057061.abelian-planar-difference-set-prime-power). The prime-power conjecture asks if a planar difference set of order $n\ge2$ in a finite abelian group forces $n$ to be a prime power. This is the exact [Gordon formulation, p. 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v1i1r6/pdf/). It is a restricted setting of the [projective-plane problem](https://www.erdosproblems.com/723).

**Partial theorem.** If a smallest counterexample to the prime-power conjecture has $n\not\equiv1\pmod3$, its group of numerical multipliers has cyclic Sylow 3-subgroup. More generally, among all abelian planar difference sets of order $n\not\equiv1\pmod3$ having noncyclic scalar Sylow 3-subgroup, any one of least order has a proper subgroup carrying a planar difference set of non-prime-power order.

The least-order statement gives a descent even if the original order is itself a prime power. We also obtain explicit restrictions on the other residue class. We use **scalar** multipliers throughout. We do not assume that the point group is cyclic.

## Input and context

Write $v(x)=x^2+x+1$. Let $G$ be abelian of order $v(n)$ with $D\subset G$ of size $n+1$ such that each nonzero element has exactly one ordered representation as $d-e$ from $D$. In particular unordered pair sums are unique including doubles. The numerical multipliers are the units modulo the exponent of $G$ taking $D$ to a translate. By [the multiplier and common translate theorems, Gordon, Theorems 2 and 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v1i1r6/pdf/#page=2), they include each prime dividing $n$, and we may translate $D$ once so that they all preserve it. In particular multiplication by $n$ preserves it.

[Ho, Proposition 7 and Theorem 8](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0840-06.pdf#page=3) relates cyclic Sylow 3-subgroups to bounds on the planar orders of group subplanes and gives cyclicity for cyclic Singer groups when the plane order is a square. See also [Jungnickel and Schmidt, Theorem 4.10](https://www3.ntu.edu.sg/home/Bernhard/Publications/pub/update1.pdf#page=17). The approach here couples three subplanes at once. It uses the signs of the cube roots on the three factors, then counts differences with precisely two nonzero coordinates outside the common subgroup.

The [finite exclusions of Gordon](https://arxiv.org/abs/2007.07292) and [asymptotic count of Peluse](https://arxiv.org/abs/2003.04929) do not give the unrestricted assertion. The formulae below impose necessary conditions only.

## Splitting the scalar action

Let $g=\gcd(3,v(n))$, either 1 or 3. When $3\mid v(n)$, substitution of $n=1+3k$ gives $v(n)\equiv3\pmod9$. Write $C$ for the 3-primary part of $G$, of size $g$. On every other primary component, $n$ has order three even modulo the underlying prime. Indeed $n^3-1=(n-1)v(n)$ and $\gcd(n-1,v(n))=g$. Those primes are at least seven.

Fix $g$ and take a least-order example for which the scalar Sylow 3-subgroup is noncyclic. Since the scalar group is abelian, there is an elementary abelian subgroup $P$ of order nine containing multiplication by $n$. All its elements act trivially on $C$. On each other primary component the image of $P$ is cyclic of order three, since the units modulo an odd prime power are cyclic. Group the components by the kernel of this action. Exactly three lines of $P$ are available as kernels, the lines other than the one generated by $n$.

All three must occur. Faithfulness requires at least two. If there were just two factors $X,Y$ outside $C$, the two kernels give independent actions on $X,Y$. Any point of $D$ nonzero in both would give four orbit points forming a nontrivial parallelogram, impossible by pair uniqueness. Thus every point of $D$ is on one of the two axes. Write $s=|D\cap C|$ and let $r,t$ count the points with nonzero $X,Y$ coordinate respectively. Both $r,t$ are positive multiples of three.

For any subgroup of $P$, the fixed points in $D$ represent every nonzero difference in the corresponding fixed subgroup of $G$ uniquely. Indeed applying the subgroup to the unique representation fixes both terms. In particular $s(s-1)=g-1$. Counting differences supported on the first axis outside $C$, on the second outside $C$, and on both gives

```math
g(|X|-1)=r(r-1+2s),\quad g(|Y|-1)=t(t-1+2s),\quad
g(|X|-1)(|Y|-1)=2rt.
```

Thus $(r-1+2s)(t-1+2s)=2g$, impossible since the left side is at least four for $g=1$ and at least 36 for $g=3$.

Consequently

```math
G=C\times H_1\times H_2\times H_3,\qquad
g|H_i|=v(m_i),\qquad v(m_1)v(m_2)v(m_3)=g^2 v(n).
```

Here the $H_i$ have pairwise coprime orders greater than one. On each axis $C\times H_i$ the points of $D$ form a planar difference set of order $m_i\ge2$ by the fixed-point argument. The $m_i$ are distinct. If $g=3$ they are all 1 modulo three. If $g=1$, counting triples of points permuted by $n$ off $C$ gives $m_i+1\equiv n+1\equiv s$ modulo three, where $s$ is zero or one. Thus the three smaller examples have the same parameter $g$ as the large one.

No point of $D$ has precisely two nonzero coordinates among the three $H_i$, again by the parallelogram argument. For points nonzero on all three, the $P$-orbits have size nine.

## Determining the three orientations

By minimality the numerical multiplier group on each axis has cyclic Sylow 3-subgroup. Both $n$ and $m_i$ act there as numerical multipliers of order three. This follows for $n$ by restriction, and for $m_i$ by the multiplier theorem applied there. Hence $n$ agrees with either $m_i$ or $m_i^2$ on that axis. In fact

```math
n\equiv m_i\quad\text{or}\quad n\equiv -1-m_i\pmod{v(m_i)}.
```

For every prime other than three dividing the axis order we have the asserted agreement modulo that prime. Both numbers being compared are simple roots of $v$ there, so the agreement lifts to the full prime power even when the group exponent is smaller. At three there is only one factor of three.

Let $\omega=(-1+\sqrt{-3})/2$. In the Eisenstein integers choose $z_i=m_i-\omega$ in the first case and $z_i=m_i-\bar\omega$ in the second. Each divides $n-\omega$ by the congruence and $z_i\bar z_i=v(m_i)$. Away from three their norms are pairwise coprime. At three, when present, each factor and $n-\omega$ have valuation one at $1-\omega$, while 3 has valuation two. Thus by unique factorization and the norm equality the product is a unit times $g(n-\omega)$.

Conjugate the equality if necessary to put at least two factors in the first orientation. The unit must be 1. Indeed the three positive orders are distinct and at least two, so the sum of absolute arguments is at most

```math
\arctan(\sqrt3/5)+\arctan(\sqrt3/7)+\arctan(\sqrt3/9)\lt 0.8.
```

The absolute argument on the right before the unit is at most $\arctan(\sqrt3/11)\lt0.16$ since $n\ge5$. The possible arguments of units are multiples of $\pi/3$.

If all orientations agree, the coefficient of $\omega$ in the product with orders $a,b,c$ is $-ab-ac-bc-a-b-c$, impossible since the right side has coefficient $\pm g$. Thus label the factors so that the product is

```math
(a-\omega)(b-\omega)(c-\bar\omega).
```

Its coefficient of $\omega$ is $ab-1-c(a+b+1)$. For $g=1$ this is $-1$ modulo three by the common residue. For $g=3$, substituting orders congruent to one modulo three makes it $-3$ modulo nine. In either case the coefficient is $-g$, fixing the sign. Comparing constant terms as well gives

```math
ab=c(a+b+1)+1-g,\qquad
n=\frac{v(c)}{g}(a+b+1)-c-1.
```

In particular $a,b\gt c$, since $(a-c)b=c(a+1)+1-g\gt0$ and likewise for $b$.

## Counting two-coordinate differences

Write $r_i=m_i+1-s$ for the number of axis points off $C$, and $w$ for the number of points with all three coordinates nonzero. Thus

```math
w=n-a-b-c-2+2s,\qquad 9\mid w.
```

Substitution gives the following necessary conditions.

| Case | $w$ | Consequence |
|---|---|---|
| $g=1$, $s=1$ | $c((c+1)(a+b+1)-2)$ | $9\mid c$ |
| $g=1$, $s=0$ | $(c+1)(c(a+b+1)-2)$ | $9\mid c+1$ |
| $g=3$, $s=2$ | $(c-1)((c+2)(a+b+1)/3-2)$ | $9\mid c-1$ |

In each row the second factor is a unit modulo three. In the last row, for example, both $c+2$ and $a+b+1$ are multiples of three.

There is also an exact restriction on how free orbits can meet the projections of axis points. For distinct $i,j,k$ index by $O$ the length-three orbits in $`H_k\setminus\{0\}`$ under $P$. Let $t_O$ count free orbits of $D$ projecting to $O$, and let $e_O$ count axis orbits projecting there. Then $`e_O\in\{0,1\}`$ since two different points off $C$ on this axis cannot differ only in $C$. We have

```math
g(|H_i|-1)(|H_j|-1)
=2r_i r_j+2w+27\sum_O t_O(t_O-1)+18\sum_O e_O t_O.
```

Indeed count differences nonzero on exactly $H_i,H_j$ among the three factors, with arbitrary $C$ coordinate. Cross differences of axis points give the first term. Within one free orbit there are exactly two choices of second point for each first point keeping the $H_k$ coordinate fixed and changing both others. For two different free orbits over the same $O$, equality of the $H_k$ coordinate occurs for 27 ordered pairs in a fixed direction since each value occurs three times in each orbit. Neither other coordinate can then agree, by uniqueness of the representations inside an axis. An axis orbit and a free orbit over $O$ give nine pairs in each direction. This exhausts the count.

## Descent when the point group has order prime to three

Suppose $g=1$ and all of $a,b,c$ are prime powers. Since $c\mid ab$, one of $a,b$ is a power of the prime $p$ underlying $c$. Interchange them if necessary and write $c=p^k$, $a=p^i c$ with $i\ge1$. The first orientation equation gives

```math
b=\frac{a+1}{p^i-1},\qquad p^i-1\mid c+1.
```

If $s=1$, all three orders are multiples of three. Thus $p=3$, whereas the displayed formula makes $b$ prime to three. If $s=0$, then $c,a\equiv-1\pmod3$. This forces $p\equiv-1\pmod3$, $k$ odd and $i$ even. Reducing $k$ modulo $i$ shows that $p^i-1$ divides a positive integer at most $p^{i-1}+1$. With $i\ge2$ this is possible only for $p=2$, $i=2$.

Now $9\mid 2^k+1$ forces $3\mid k$ by the order of two modulo nine. Hence $c\equiv1\pmod7$, so $a=4c\equiv4$ and $b=(4c+1)/3\equiv4$ modulo seven. Both $v(a)$ and $v(b)$ are divisible by seven, contradicting coprimality. This proves the descent. In a smallest counterexample of the stated residue classes, any least-order example with noncyclic scalar Sylow 3-subgroup for $g=1$ would have order at most the counterexample order. The descent would produce a strictly smaller counterexample, as required.

## Remaining case and limits

For $g=3$ set $A=(a-1)/3$, $B=(b-1)/3$ and $C'=(c-1)/3$. Then $AB=C'(A+B+1)$ and $3\mid C'$, so at least one of $a,b$ is also 1 modulo nine. The change of variables does not preserve prime powers. In particular the previous divisibility argument does not extend.

The reduction also leaves all examples with cyclic scalar Sylow 3-subgroup to be addressed. It is a necessary condition on a smallest counterexample, not an exclusion of arbitrary non-prime-power orders. Written research by OpenAI Codex for Cinna Davis, 14 December 2026. See [the issue](https://github.com/1337isnot1337/solved-conjectures/issues/2441) for the bounded prior-art screen and its limits.
