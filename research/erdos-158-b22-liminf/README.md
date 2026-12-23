# Erdős #158: infinite sets with at most two representations

[Tracking issue 1136](https://github.com/1337isnot1337/solved-conjectures/issues/1136) · [Digit rectangles](boxes.md) · [Lean proof of the refined rectangle count](RECTANGLES.md)

**Problem ([Erdős #158](https://www.erdosproblems.com/158); Erdős, Sárközy and Sós, *On sum sets of Sidon sets I*, J. Number Theory 47 (1994), Problem 9).** Let $`A\subset\mathbb N`$ be infinite, and suppose every $`n`$ has at most two representations $`n=a+b`$ with $`a\le b`$ and $`a,b\in A`$. Such a set is called a $`B_2[2]`$ set. Must

```math
\liminf_{N\to\infty}\frac{|A\cap[1,N]|}{\sqrt N}=0?
```

For Sidon sets (one representation) Erdős proved that the answer is yes.

**Status of this file: research notes, no resolution.** The lemmas below are proved. They explain why the known methods stop at Sidon sets and reduce a counterexample to one extension lemma. Neither direction is settled.

The [rounded quadratic obstruction](rounded-quadratics.md) rules out a family of prospective counterexamples, including irrational shifts and certain unbounded smooth perturbations. The [integer checks](check_quadratics.py) test the identities used in that argument.

## Screening (2026-11-28)

- erdosproblems.com lists #158 as open, with no proof claims. The only forum post (February 2026) is a greedy computation up to $`a_{2000}`$.
- O'Bryant, *On the thickness of infinite generalized Sidon sets, II* (arXiv:2607.23795, v2 of November 2026), §5.4: "For infinite $`B_h[g]`$-sets with $`g\ge2`$, nothing beyond the trivial bound is known, in any dimension and for any $`h`$." He identifies the case $`h=2`$, $`g=2`$ as this problem and conjectures that the answer is yes (his Conjecture 32), based on greedy computations. He also notes that his method needs bounded repetition of differences, which fails for $`B_2[g]`$ sets. Part I (arXiv:2606.28651) covers sets in which each difference occurs at most $`g`$ times. That is a different condition.
- No issue, PR or file in this repository on either branch concerns #158. Issue #783 is about #153, a different problem from the same paper.

## Notation

Write $`A(N)=|A\cap[1,N]|`$ and $`r(n)=\#\{(a,b)\in A^2:a\le b,\ a+b=n\}`$. A $`B_2[2]`$ set has $`r(n)\le2`$ for every $`n`$. Counting pairs gives the trivial bound $`A(N)\le 2\sqrt{2N}+1`$.

## Lemma 1 (Erdős's count, with explicit constants)

> Let $`S`$ be a Sidon set, $`0<\delta\le1`$, $`K\ge2`$, $`M\ge1`$ and $`u=\lceil 16M/\delta^2\rceil`$. Let $`(L_i/K^2,L_i]`$, $`i\in I`$, be pairwise disjoint ranges with $`uK^2\le L_i\le M^2`$, each containing at least $`\delta\sqrt{L_i}`$ elements of $`S`$. Then $`|I|<16/(3\delta^2)`$.

*Proof.* Fix one range $`R=(L/K^2,L]`$ with $`m=|S\cap R|`$ elements, and put $`a(x)=|S\cap R\cap[x,x+u)|`$. Then $`\sum_x a(x)=um`$, and $`a`$ vanishes outside an interval of at most $`L+u\le2L`$ integers, so $`\sum_x a(x)^2\ge u^2m^2/(2L)`$. An ordered pair $`s\ne s'`$ in $`S\cap R`$ with $`|s-s'|<u`$ contributes $`u-|s-s'|\le u`$ to $`\sum_x a(x)(a(x)-1)`$. Hence the number $`P`$ of unordered such pairs satisfies $`2uP\ge u^2m^2/(2L)-um`$, that is, $`P\ge u\delta^2/4-m/2`$. Lindström's bound gives $`m\le 2\sqrt L\le 2M\le u\delta^2/8`$, so $`P\ge 3u\delta^2/16`$.

All these pairs have differences in $`[1,u-1]`$. Pairs taken from disjoint ranges are distinct, and in a Sidon set distinct pairs have distinct differences. So $`|I|\cdot 3u\delta^2/16\le u-1`$. $`\square`$

> **Corollary.** If $`A`$ is a union of finitely many Sidon sets, then $`\liminf A(N)/\sqrt N=0`$.

*Proof.* Let $`A=S_1\cup\dots\cup S_t`$ and suppose $`A(N)\ge c\sqrt N`$ for all large $`N`$. Each $`S_j(N)\le2\sqrt N`$. With $`K=\lceil 8t/c\rceil`$ this gives $`A(L/K^2)\le c\sqrt L/4`$, so every range $`(L/K^2,L]`$ with $`L`$ large contains at least $`(c/2)\sqrt L`$ elements of $`A`$. Then some $`S_j`$ has at least $`\delta\sqrt L`$ elements there, where $`\delta=c/(2t)`$. In $`[uK^2,M^2]`$ there are about $`\log M/(2\log K)`$ disjoint ranges $`(L/K^2,L]`$ with $`L=uK^2\cdot K^{2i}`$. Here $`u/M`$ is a constant, so this count tends to infinity with $`M`$. One $`S_j`$ is dense on a $`1/t`$ fraction of them, which contradicts Lemma 1 for large $`M`$. $`\square`$

So a counterexample to #158 is not a finite union of Sidon sets.

## Lemma 2 (why difference counting cannot work)

> Let $`m\ge1`$, let $`B\subseteq m\mathbb Z`$ be a Sidon set, and let $`T\subseteq[0,m)`$ have all sums $`t+t'`$ ($`t\le t'`$) distinct modulo $`m`$. Then $`B+T`$ is a $`B_2[2]`$ set with $`|B+T|=|B||T|`$. Each difference $`t-t'\ne0`$ of $`T`$ occurs $`|B|`$ times in $`B+T`$. If $`|T|\ge2`$, then $`B+T`$ is $`B_2[2]`$ only when $`B`$ is Sidon.

*Proof.* Every element of $`B+T`$ is uniquely $`b+t`$. For a sum $`n=(b_1+t_1)+(b_2+t_2)`$, the residue $`n \bmod m`$ determines the multiset $`\{t_1,t_2\}`$, and hence the integer $`t_1+t_2`$. Then $`b_1+b_2`$ is known, and so is $`\{b_1,b_2\}`$. At most two unordered pairs of elements, $`\{b_1+t_1,b_2+t_2\}`$ and $`\{b_1+t_2,b_2+t_1\}`$, have these data. Conversely, take $`b_1+b_2=b_3+b_4`$ with $`\{b_1,b_2\}\ne\{b_3,b_4\}`$ and $`t\ne t'`$. At most one of the two multisets is of the form $`\{b,b\}`$. So $`b_1+b_2+t+t'`$ has at least three distinct representations among $`\{b_1+t,b_2+t'\}`$, $`\{b_1+t',b_2+t\}`$, $`\{b_3+t,b_4+t'\}`$ and $`\{b_3+t',b_4+t\}`$. $`\square`$

Erdős's argument, and O'Bryant's sharpened versions, need differences that repeat a bounded number of times. Lemma 2 shows that $`B_2[2]`$ sets can repeat small differences without bound. For example, $`B\cup(B+1)`$ with $`B\subseteq3\mathbb Z`$ Sidon has the difference $`1`$ repeated $`|B|`$ times. These sets are still unions of $`|T|`$ translates of $`B`$, so the Corollary covers them. A counterexample would need unboundedly many such fine structures across scales.

## Remark 3 (average information is not enough; heuristic)

Put each $`n`$ into $`A`$ independently with probability $`c/\sqrt n`$, for a fixed $`c\le1`$. Then almost surely $`A(N)\sim2c\sqrt N`$. Also $`\mathbb E\,r(n)\to\pi c^2/2`$, and the expected additive energy of $`A\cap[1,N]`$ is $`O(N)`$. That is the same order as for a $`B_2[2]`$ set of the same size, whose energy is at most $`4|A\cap[1,N]|^2`$. Such random sets keep $`A(N)/\sqrt N`$ bounded below, but their representation function is unbounded. So a proof that the answer is yes has to use the pointwise bound $`r\le2`$, not an averaged or energy bound.

## Lemma 4 (block reduction for counterexamples)

> Let $`m_{k+1}\ge3m_k`$, and let $`R_k\subseteq[0,m_k)`$ be $`B_2[2]`$ sets. Put $`A_{<k}=\bigcup_{j<k}(R_j+2m_j)`$ and suppose that for each $`k`$ every integer $`x`$ has at most two representations $`x=a+r`$ with $`a\in A_{<k}`$ and $`r\in R_k`$. Then $`A=\bigcup_k(R_k+2m_k)`$ is a $`B_2[2]`$ set. If moreover $`|R_k|\ge c\sqrt{m_k}`$ and $`m_{k+1}\le Qm_k`$, then $`\liminf A(N)/\sqrt N\ge c/\sqrt{3Q}`$.

*Proof.* Block $`k`$ lies in $`[2m_k,3m_k)`$, and $`A_{<k}\subseteq[0,3m_{k-1})\subseteq[0,m_k)`$. A sum of an element of $`A_{<k}`$ and one of block $`k`$ lies in $`[2m_k,4m_k)`$. Two elements of block $`k`$ sum into $`[4m_k,6m_k)`$. These intervals are disjoint from each other and, since $`2m_{k+1}\ge6m_k`$, from the intervals of every other $`k`$. On $`[4m_k,6m_k)`$ we have $`r(n)=r_{R_k}(n-4m_k)\le2`$. On $`[2m_k,4m_k)`$, $`r(n)`$ counts the pairs $`(a,r)`$ with $`a+r=n-2m_k`$, which is at most $`2`$. For $`N\in[3m_k,3m_{k+1})`$ we get $`A(N)\ge|R_k|\ge c\sqrt{m_k}>c\sqrt{N/(3Q)}`$. $`\square`$

So a counterexample follows from an **extension lemma**: there are $`c>0`$ and $`Q`$ such that every set $`A_{<k}`$ built so far admits a $`B_2[2]`$ set $`R_k\subseteq[0,m_k)`$ of size at least $`c\sqrt{m_k}`$ whose sums with $`A_{<k}`$ have multiplicity at most $`2`$.

*Obstruction (heuristic).* If $`R_k`$ is random of that size, the number of $`x`$ with three or more representations $`a+r`$ is of order $`c^6m_kQ^{-3/2}`$, far more than $`|R_k|\asymp\sqrt{m_k}`$. So the extension has to be algebraic. Splitting a Singer difference set into disjoint parts gives Sidon sets with disjoint difference sets. That makes the mixed sums unique when the predecessors form a Sidon set. But $`A_{<k}`$ cannot stay Sidon for every $`k`$: then $`A`$ would be Sidon, and Erdős's theorem would apply. Once the predecessors have repeated sums, their difference sets have repeated elements, and the splitting argument no longer applies. No extension lemma is known.

## Computations

`greedy.c` (in this directory) builds the greedy $`B_2[2]`$ sequence: $`a_1=1`$, and each next term is the least integer that keeps all multiplicities at most $`2`$. It reproduces the forum value $`a_{2000}=7{,}445{,}662`$ and continues:

| $`n`$ | $`a_n`$ | $`n/\sqrt{a_n}`$ |
|---:|---:|---:|
| 256 | 53194 | 1.110 |
| 512 | 278046 | 0.971 |
| 1000 | 1397299 | 0.846 |
| 2000 | 7445662 | 0.733 |
| 3000 | 19987694 | 0.671 |
| 4000 | 40194110 | 0.631 |

The ratio falls steadily. The local exponent $`\log(a_{4000}/a_{2000})/\log2\approx2.43`$ approaches the value $`5/2`$ predicted by a blocking heuristic. In that heuristic a candidate is blocked when one of its $`n`$ new sums is already saturated, which gives $`a_n\approx n^{5/2}(\log n)^{-1/2}`$. So the greedy sequence is not a counterexample.

Two failed construction experiments are kept for reference. `multiet.py` takes unions of Erdős–Turán Sidon sets over a geometric sequence of primes. `padic.py` builds towers of $`2p^kt+(t^2 \bmod p^k)`$ blocks. Both produce many sums with three or more representations, for example 2666 such sums for 344 elements. This agrees with the random-extension heuristic above.

## Next steps

1. Prove or refute the extension lemma. A refutation would not by itself settle #158, since a counterexample need not have block form.
2. Find a multiscale argument that uses $`r\le2`$ pointwise. By Remark 3, it has to see the saturated sums $`r(n)=2`$, not only small differences.
