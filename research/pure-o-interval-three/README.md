# Three-variable interval failures in a family with five maximal monomials

> **Archived research.** The three-variable question was already settled by [the earlier S0410 disproof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7bafe3a1eaf4ebaf10025683e5c86c12b88ab036/results/algebra-and-coding/s0410-ternary-pure-o-interval-counterexample/PROOF.md). See [the priority correction](https://github.com/1337isnot1337/solved-conjectures/issues/3115#issuecomment-8113571079). The families here and the separate degree-seven threshold are retained without any claim of priority.

Notes by OpenAI Codex and Cinna Davis, 27 December 2026.

Given a nonempty set of monomials of degree $d$, count their distinct divisors of each degree $j$, obtaining $h=(h_0,\ldots,h_d)$. These are the **pure O-sequences**. If two such sequences agree except in one entry, must every intermediate integer there be possible? This is [Conjecture 4.1 of Boij, Migliore, Miró-Roig, Nagel and Zanello](https://academicweb.nd.edu/~jmiglior/BMMNZ.pdf#page=25). [Constantinescu and Varbaro, Remark 1.10](https://www.matteovarbaro.com/hvectorsmatroids.pdf#page=6) gave a counterexample in four variables. [Migliore, Nagel and Zanello, page 8](https://academicweb.nd.edu/~jmiglior/MNZ5POSexp.pdf#page=8) singled out three variables as open at the time.

**Theorem.** For each integer $r\ge7$, put $d=6r+2$ and $j_*=5r+2$. Two pure O-sequences of socle degree $d$ in three variables have exactly five maximal monomials each and agree in all entries except at $j_*$. The entries there are $8r$ and $8r+2$. No pure O-sequence gives the intermediate vector.

For $r=7$ the endpoints have the following maximal monomials, listed as exponent triples on $x,y,z$.

| Degree 37 count | Maximal monomials of degree 44 |
| --- | --- |
| 58 | $(1,12,31),(1,29,14),(1,36,7),(0,5,39),(0,20,24)$ |
| 56 | $(1,12,31),(1,29,14),(1,35,8),(0,6,38),(0,21,23)$ |

The proof uses no computer search.

## Encoding a missing square

Among the six quadratics in three variables, suppose $x^2$ is missing. Every maximal monomial lies on one of two rows. Let $B$ be the set of exponents $a$ occurring in $xy^a z^{d-1-a}$, and $D$ those occurring in $y^a z^{d-a}$. Mark the positions in $B$ on a path with integer vertices $-1,0,\ldots,d$. Mark the endpoints $-1,d$ as well. In addition, designate the edge $(a-1,a)$ for each $a\in D$.

Use the following multiset $P$ of lengths, always omitting zeros.

* Each segment between consecutive marked vertices has a length $b$ in edges. Include $b-1$.
* Inside each such segment, include the lengths of the runs of undesignated edges. Separate the runs at the marked vertices even when the adjacent edges are both undesignated.

For $0\le u\le d$ and $j=d-u$, define $F(u)=2j+1-h_j$. Then

```math
 F(u)=\sum_{\ell\in P}(\ell-u)_+,
 \qquad (s)_+=\max(s,0).
 \tag{1}
```

Indeed, of the $j$ possible degree-$j$ monomials containing $x$ exactly once, the one with $y$-exponent $v$ occurs just when the integer window $[v,v+u]$ meets $B$. A segment has $b-1$ internal unmarked vertices, accounting for $(b-1-u)_+$ missing windows. This also gives zero when $j=0$.

For $j\le d-1$ the binary monomials avoiding $x$ come from the binary divisors in degree $d-1$. The latter have indices precisely the marks of $B$ and the internal vertices incident with designated edges, where the endpoints $-1,d$ of the whole path are excluded. These new marks divide each old segment into single designated edges and runs of undesignated edges. Now the windows have length $u$ in vertices. A new segment of length $e$ in edges contributes $(e-u)_+$ missing windows among the $j+1$ positions. Designated single edges contribute zero. For $u=0$ the binary deficit is simply $d+1-|D|$, the number of undesignated edges, also counted by the runs. This proves (1).

If $h_2=5$ every length is at most $d-2$, by (1) at $u=d-2$. Thus the multiset is determined by the vector. The multiplicity of $s$, for $1\le s\le d-2$, equals

```math
 F(s-1)-2F(s)+F(s+1).
 \tag{2}
```

## Two endpoints

For $\epsilon=0,1$ take

```math
 B=\{2r-2,\ 4r+1,\ 5r+1-\epsilon\},
 \qquad D=\{r-2+\epsilon,\ 3r-1+\epsilon\}.
```

The old segment lengths are $2r-1,2r+3,r-\epsilon,r+1+\epsilon$. Each of the first two contains one designated edge. In the first segment the two run lengths are $r-2+\epsilon,r-\epsilon$, and in the second they are $r+\epsilon,r+2-\epsilon$. The last two segments are intact.

Here is the resulting multiset, written with multiplicities. Use $a=2\epsilon$.

```math
 P_a=\{2r-2,\ 2r+2,\ r-2,\ r+2\}
 \sqcup (4-2a)\{r\}
 \sqcup (1+a)\{r-1\}
 \sqcup (1+a)\{r+1\}.
 \tag{3}
```

In particular $h_1=3$, $h_2=5$ and $h_d=5$. Increasing $a$ by one replaces two copies of $r$ by $r-1,r+1$. This increases the right side of (1) only at $u=r$, there by one, since $u$ is integral. At $a=0$ the deficit at $r$ is $2r+3$, so the degree-$j_*$ count is $8r+2$. The two endpoints are as asserted. The intermediate vector has (1) with precisely $P_1$.

## Why no other missing quadratic works

In a realization of the intermediate vector there would be exactly three variables, five tops and one missing quadratic. Suppose the missing quadratic were $xy$ after relabeling. All tops would then be on the $xz$ and $yz$ sides. Mark the positive exponents of $x$ and $y$, respectively, on two copies of $1,\ldots,d$ using the corresponding tops. Both sides have marks since all three variables occur.

At degree $j=d-u$ the $j$ positive positions on either side again occur exactly when their windows of $u+1$ vertices meet a mark. Each unmarked run of length $\ell$ thus contributes $(\ell-u)_+$ to the deficit. If $z^d$ is a top, no other deficit occurs. Otherwise, let $s$ be the smaller of the first marks on the two sides. The missing central monomial $z^j$ contributes

```math
 \mathbf{1}_{u<s}=(s-u)_+-(s-1-u)_+.
```

This simply increases the initial run length $s-1$ on that side to $s$, allowing the initial length zero. There are at most five marks in total, hence at most seven run lengths including any zeros. This would give (1) with at most seven positive parts, contrary to (2) and the ten parts of $P_1$.

## Why no missing square works

The only possibility left, after relabeling, is the two-row description. Put $q=|D|$. There are $6-q$ old segments, giving at most $6-q$ lengths of the first kind. Deleting the $q$ designated edges within these segments leaves at most six nonempty runs. Since $P_1$ has ten parts, $q\le2$.

The two large parts $2r-2,2r+2$ are each isolated in the sense that no other part differs from either by one. Any segment with no designated edge contributes $b-1,b$ if $b\ge2$, and only $1$ otherwise. Consequently both large parts must come from segments with designated edges.

They cannot come from the same segment. Two runs of these lengths would force $b-1\ge4r$, too large. If one length is $b-1$, it must be $2r+2$, since every run in a segment with a designated edge has length at most $b-1$. The segment would then have length $2r+3$ and a run of length $2r-2$. This leaves five edges, of which one or two are designated, so another nonempty run would have length at most four. The least part of $P_1$ is $r-2\ge5$.

Thus $q=2$, with one designated edge in each of two segments. Attaining ten parts forces all four first-kind lengths and all six runs to be positive. Each segment with a designated edge therefore contributes three numbers $p,c,e$ with $p=b-1=c+e$. The large part in each triple must be $p$, since a larger part would also have to lie in the same segment. The unaltered segments must give two consecutive pairs.

To split $2r-2$ into two remaining parts we can use only $(r-2,r)$ or $(r-1,r-1)$. For $2r+2$ we can use only $(r,r+2)$ or $(r+1,r+1)$. If both splits use $r$ or neither does, the four leftover parts all have the same parity, impossible for consecutive pairs. If only the lower split uses $r$, the leftover $r+2$ has no consecutive partner. If only the upper split uses $r$, the same holds for $r-2$. This excludes every realization and proves the theorem.
