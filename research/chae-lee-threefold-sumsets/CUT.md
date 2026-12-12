# The exponent for fourfold sumsets

Let $G$ be a finite abelian group of order $n$. Write $kA$ for sums of exactly $k$ elements of $A$, with repetition allowed. Write $f_k(G)$ for the largest integer $f$ such that every subset of $G$ missing at most $f$ points equals $kA$ for some $A$. This is the threshold in [Chae and Lee, v2, pp. 1–2 and Conjecture 5.1, p. 20](https://arxiv.org/pdf/2610.08629v2#page=20).

**Theorem.** Fix $k\ge4$. Put $j=\lfloor k/2\rfloor$, and let $E=(\log n)^{2/3}(\log\log n)^{1/3}$. Uniformly over finite abelian groups as $n\to\infty$,

```math
 f_k(G)\le n^{(k-j)/(2k-j-1)}\exp(O_k(E)).
```

For $k=4$ the exponent is $2/5$. Together with the [lower bound in the original disproof](README.md) this gives

```math
 f_4(G)=n^{2/5+o(1)}
```

for all cyclic groups of odd order, more generally for odd-order groups with a bounded number of generators, and for all elementary abelian groups of odd order. The upper bound itself needs no condition on multiplication by $k$. For example it gives exponents $3/7$ for $k=5$ and $3/8$ for $k=6$. The sharp exponents for these two cases remain open in this work.

The [previous upper bound](UPPER.md) controlled the size of the input $A$. We instead control the size of the intermediate sumset $jA$. The first set of holes makes $jA$ small. By weighted separation, we can then remove a few summands from $A$ so that the sums involving any remaining summand cover at most a quarter of the group. To reach three quarters, the removed summands alone would have to generate half the group. The second set of holes rules this out.

## Splitting the input

For any nonempty $A$ and any real $r>0$ there is a partition $A=R\sqcup Y$ such that

```math
 r^{k-1}|R|+|Y+(k-1)A|\le r^{k-j}|jA|. \tag{1}
```

Use the addition graph with levels $V_i=(i+1)A$ for $0\le i\le k-1$, taking separate copies of the levels. From $x$ at any level before the last draw edges to $x+a$ at the next level for every $a\in A$. This is a commutative graph in Plünnecke's sense. Across an edge of increment $a$, translating the successors of its endpoint by $-a$ matches them to successors of its start. Translating the predecessors of its start by $a$ gives the other matching.

Give level $i$ weight $r^{-i}$ per vertex. By [Petridis, *Plünnecke's Inequality*, v3, Lemma 3.3, p. 6](https://arxiv.org/pdf/1101.2532v3#page=6), some minimum-weight set meeting every path from the first to the last level lies entirely in those two levels. Its weight is at most $r^{-(j-1)}|jA|$, since the whole intermediate level $V_{j-1}$ meets every such path. Let $R$ be the vertices selected at level zero, and $Y=A\setminus R$. Every vertex of $Y+(k-1)A$ ends a path from $Y$ and must therefore be selected at the last level. Multiplying the weight inequality by $r^{k-1}$ proves (1).

## Two choices of holes

Put $r=n^{1/(2k-j-1)}$ and $m=\lceil r^{k-j}\rceil$. We will use the identities

```math
 n=r^{k-1}r^{k-j},\qquad r^{k-j}=n^{(k-j)/(2k-j-1)}.
```

**First set.** The [forbidden-sums theorem, issue 1378](https://github.com/1337isnot1337/solved-conjectures/blob/702da91b92c31c90afb404441943be0cf81340c4/research/random-cayley-independence/FORBIDDEN-SUMS.md) gives a set $T_0$ of size at most $m\exp(O(E))$ meeting every translate of $X+X$ whenever $|X|>r^{k-1}/4$. Indeed that theorem gives $T_0+((-X)\mathbin{\widehat{+}}(-X))=G$ for $|X|>(n/|T_0|)\exp(CE)$, with an absolute constant $C$ after converting logarithms. Choose $|T_0|=\lceil4m\exp(CE)\rceil$, which is less than $n$ for large $n$. The restricted sums there also belong to the ordinary sumset.

If $A$ is nonempty and $kA$ misses $T_0$, then

```math
 |jA|\le r^{k-1}/4. \tag{2}
```

Indeed $kA$ contains $(jA)+(jA)$ when $k=2j$ and contains its translate by any $a\in A$ when $k=2j+1$.

**Second set.** There exists a set $T_1$ of at most $\lceil 3m\log_2 n\rceil$ points meeting $kR$ for every $R$ satisfying $|R|\le m$ and $|kR|\ge n/2$. Draw that many independent uniform points of $G$ and discard repetitions. For a fixed such $R$ the miss probability is at most $n^{-3m}$. There are at most $(m+1)n^m$ choices of $R$, so the union bound proves existence.

## Contradiction

The set $T=T_0\cup T_1$ has size at most $m\exp(O_k(E))=o(n)$. Suppose $G\setminus T=kA$. Then $|kA|\ge3n/4$ for large $n$. By (1) and (2) there is a partition with

```math
 r^{k-1}|R|+|Y+(k-1)A|\le n/4.
```

It follows that $|R|\le r^{k-j}/4\le m$. Every representation either has a summand in $Y$ or uses only $R$. Hence

```math
 |kR|\ge |kA|-|Y+(k-1)A|\ge n/2 .
```

The second set of holes must meet $kR\subseteq kA$, a contradiction. This proves the upper bound.

## Scope and audit

* This strengthens the answer to [issue 1471](https://github.com/1337isnot1337/solved-conjectures/issues/1471). It uses the written arbitrary-group forbidden-sums theorem linked above, including its subpolynomial loss. That theorem credits Shouqiao Wang's interval construction. The earlier disproof of Chae and Lee's conjecture is independent of this input.
* The middle level is $jA$ even for odd $k$. The translate in that case uses the spare summand. The small set $R$ may depend on both sets of holes, which is why we exclude **all** such sets in advance. Neither disjointness of the two hole sets nor disjointness of the two parts of $kA$ is used.
* Run `python3 -I -O -B check_cut.py` in this directory. It enumerates all nonempty inputs in 13 groups of order at most ten and $4\le k\le9$. The check covers 728,652 endpoint decompositions and 92,130 minima with five rational weights. It verifies (1) with integer arithmetic and checks the covering split and the last implication. The asymptotic existence of the holes rests on the proof.
* I repeated the [original source screen](SOURCES.md) on 12 December 2026 UTC with searches for fourfold sumsets, the exponent $2/5$, higher dense sumset thresholds, thin bases and the Chae–Lee citation record. Searches of indexed papers, Semantic Scholar, DataCite, the OpenAI math index and the repository did not locate this upper bound. OpenAlex reported two citations but rate-limited the citation list. The Hexagon and Palomar endpoints denied access. This is a bounded search.
* The proof and checks are by the authoring session. There is no independent review or Lean verification.
