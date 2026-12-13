# Exact forbidden subset sums at the least nondivisor

Let $`[N]=\{1,\ldots,N\}`$ and write $`\Sigma(A)`$ for the sums of subsets of $A$, including the empty set. Put

```math
F(N,t)=\max\{|A|: A\subseteq [N],\ t\notin\Sigma(A)\}, \qquad
q=\min\{j\ge1:j\nmid t\}.
```

Both arguments of $F$ are positive integers. The second is the forbidden sum. All logarithms are natural.

## Theorem 1. Exact size and structure

There is an absolute $a>0$ with the following property. Put $`\eta=\exp(-a(\log N)^{1/9})`$. For all sufficiently large $N$, uniformly for

```math
(q-1+\eta)N\le t\le N(\log N)^2,
```

one has

```math
F(N,t)=\lfloor N/q\rfloor+q-2.
```

In fact, for every $`A\subseteq[N]`$ of size at least $`\lfloor N/q\rfloor-\eta^2 N`$, avoidance of $t$ is equivalent to avoidance of its residue modulo $q$ by the subset sums of the nonmultiples of $q$ in $A$. There are at most $q-2$ such nonmultiples in any avoiding set of this size.

Every maximizer consists of all multiples of $q$ and precisely $q-2$ other elements. For $q\ge3$ their residues have the following form, and every such choice works. For a unit $u$ modulo $q$ take $i$ copies of $u$ and $q-2-i$ copies of $-u$, where $`0\le i\le q-2`$ and

```math
(i+1)u\equiv t\pmod q.
```

If $`t\ge2N+1`$, there is a second exact formula at the complementary cutoff,

```math
F(t-N-1,t)=\lfloor t/2\rfloor-N+\lfloor N/q\rfloor.
```

Every maximizer at this cutoff has exactly the multiples of $q$ in its first $N$ positions.

### Corollary 2. Matijasevick's Conjecture 9.4

For each fixed $`0<c\le1`$ and all sufficiently large odd $t$,

```math
F(\lfloor ct\rfloor,t)=\left\lfloor\frac{\lfloor ct\rfloor}{2}\right\rfloor.
```

If $c\lt1$, the even numbers form the unique maximizing set.

Indeed, $q=2$ and for $c\lt1$ the ratio $`t/\lfloor ct\rfloor`$ tends to a constant strictly larger than one. Apply Theorem 1. When $c=1$, omit $t$ itself and take at most one element from each complementary pair. The even numbers attain the bound. This last case was already known.

### Consequences for the original question

For each fixed integer $k\ge2$, the strict cutoff in [Erdős and Graham, p. 59](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=55) is $`N=\lceil t/k\rceil-1`$. The first formula is exact there for all sufficiently large $t$ with $q\le k$. It also applies for $`N=\lfloor t/k\rfloor`$ under the same restriction. For $q=3$, the two formulas give eventual exact answers at every fixed linear cutoff $`0<c<1`$ except $c=1/2$. For larger $q$, they give both outer ranges, where $`\min(c,1-c)<1/(q-1)`$, along that fixed least-nondivisor class.

The upper cutoff $`N(\log N)^2`$ in Theorem 1 can be joined to [Conlon, Fox and Pham, Theorem 1.7](https://arxiv.org/abs/2104.14766). In particular the size formula holds throughout

```math
(q-1+\eta)N\le t\le \frac{N^2}{12(\log N)^2}
```

for all sufficiently large $N$. Their result gives the size in the overlapping large-target range. We make the structural assertion here only in the stated range of Theorem 1.

## 1. Preparations

The integer $q$ is a prime power $p^e$. Otherwise its proper prime-power factors would all divide $t$, hence so would $q$. Thus $`p^{e-1}\mid t`$ and $`p^e\nmid t`$. In the cyclic group of order $q$, **every nonzero subgroup contains the residue of** $t$.

Also $`q=O(\log(2t))`$. To see this, set $b=q-1$. Every binomial coefficient $`\binom bj`$ divides $`\mathop{\mathrm{lcm}}(1,\ldots,b)`$. Indeed Legendre's formula gives at most one unit of valuation for each prime power at most $b$ of the relevant prime. This least common multiple divides $t$, whereas the largest binomial coefficient is at least $`2^b/(b+1)`$.

Let $`r_3(N)`$ denote the largest size of a subset of $[N]$ without a nonconstant three-term arithmetic progression. We use the following finite parameters,

```math
h=\lceil 4qt/N\rceil,\qquad
R=\lceil 3\sqrt h\,r_3(N)\rceil+h+2.
```

We prove both exact formulas under the finite hypotheses

```math
100q^2R\le N,\qquad t\ge(q-1)N+100q^2R. \tag{1}
```

For the stability assertion we will explicitly allow an additional size loss $s\ge0$ by **increasing** $R$ by $s$ in (1) and throughout the argument. Take $s$ integral. With $s=0$ this proves the exact statements. For the asymptotic theorem use [Bloom and Sisask, Theorem 1](https://arxiv.org/abs/2309.02353) in the form

```math
r_3(N)\le N\exp(-b_0(\log N)^{1/9})
```

for an absolute $b_0>0$ and large $N$. Choose $`0<a<b_0/3`$. In the stated range $`q=O(\log N)`$ and $`h=O((\log N)^3)`$. Thus even with $`s=\lfloor\eta^2N\rfloor`$ the enlarged value satisfies $`100q^2 R=o(\eta N)`$, proving (1). For fixed $q$ and a fixed ratio bounded away from the lower endpoint, qualitative Roth suffices.

## 2. Recovering the divisor at nearly critical density

Fix $`A\subseteq[N]`$ with $`|A|\ge\lfloor N/q\rfloor-s`$ and $`t\notin\Sigma(A)`$. From now on $R$ includes the additional $s$.

Retain in $G$ those elements of $A$ which are midpoints of at least $h$ distinct unordered pairs of different elements of $A$. The midpoint argument of [Matijasevick, Lemma 2.2](https://arxiv.org/abs/2611.17205) gives

```math
m:=|G|\ge N/q-R,
```

and $t$ cannot be a sum of at most $h$ elements of $G$ with repetitions allowed. Here are the details. The discarded set $U$ spans at most $`h|U|`$ nontrivial three-term progressions. Retain its elements independently with probability $`z=1/\sqrt{2h}`$ and delete one point from each surviving progression. This gives

```math
r_3(N)\ge (z-hz^3)|U|=\frac{|U|}{2\sqrt{2h}}.
```

If a representation had a repeated term $g$, replace two copies by a pair centered at $g$ disjoint from all the values currently used. The pairs for one center are disjoint, and fewer than $h$ distinct values are in use. This strictly decreases the number of repetitions and creates no new one. Every still repeated term belongs to $G$, so iteration would give a subset of $A$ summing to $t$.

Put $`d=\gcd(G)`$ and $`L=\max(G)/d`$. Since $`m-1>N/(q+1)`$ by (1), we have $`d\le q`$. We show that equality is forced. Suppose $`d<q`$, so $d$ divides $t$. For the set

```math
B=\{0\}\cup\{g/d:g\in G\}
```

write $`L-1=k(m-1)+r`$, $`0\le r<m-1`$. It has minimum zero, maximum $L$, size $m+1$ and gcd one. We have $`1\le k\le q`$ since $`L\ge m`$ and $`m-1>N/(q+1)`$. Also $`h\ge2k`$. By [Lev, Theorem 10(i)](https://arxiv.org/abs/2110.03554v2), the sums of $h$ elements of $B$ with repetition contain the entire interval

```math
[b,hL-b],\qquad b=k(L-m+r).
```

At the upper end, $`b\le kL`$, $`L\ge m\ge N/(2q)`$ and $`h\ge4qt/N`$, so $`hL-b\ge hL/2\ge t\ge t/d`$.

If $`k\le q-1`$, then $`b\le(q-1)L\le t/d`$. The essential case is $k=q$, which a positive density surplus would have excluded. Here $`L\ge q(m-1)+1>N/2`$, forcing $d=1$. Substituting the remainder, we get

```math
\begin{aligned}
b &= q\big(2L-(q+1)m+q-1\big)
  \\ &\le (q-1)N+q(q+1)R+q(q-1)
  \\ &\le t.
\end{aligned}
```

Thus $`t/d`$ lies in the interval in every case. Dropping zeros and multiplying by $d$ gives the forbidden representation from $G$. We conclude that $d=q$. In particular $A$ contains all but at most $R$ of the multiples of $q$ up to $N$.

## 3. Completing a residue with distinct multiples

Write $`P=\lfloor N/q\rfloor`$. We will use the following observation twice. If $`C\subseteq[P]`$ omits at most $R$ numbers, then

```math
[12R,hP]\subseteq\Sigma(C). \tag{2}
```

Indeed $`P\ge100qR-1`$. For an integer $z$ in that interval, while the remainder exceeds $`3P/2`$, subtract an unused member of $C$ at least $P/2$. There are more than $2h$ such members and fewer than $2h$ subtractions, since the initial value is at most $hP$ and all remainders stay positive. The last subtraction, if any, leaves more than $P/2$. The resulting remainder $w$ therefore lies between $12R$ and $`3P/2`$. At most $`R+2h\le3R`$ entries of $[P]$ are unavailable. The unordered pairs of distinct entries adding to $w$ are disjoint. There are at least

```math
\frac{\min(w,2P-w)-2}{2}>3R
```

such pairs, so one completes the representation.

Apply (2) to $`C=\{j\le P:qj\in A\}`$ with positive $j$. Consider the list of residues of the nonmultiples of $q$ in $A$. If some sublist sums to $t$ modulo $q$, choose a shortest such sublist. Its partial sums including zero are distinct, so it has at most $q-1$ terms. Let $x$ be the sum of the corresponding elements of $A$. Then

```math
12R\le\frac{t-(q-1)N}{q}\le \frac{t-x}{q}\le\frac tq\le hP.
```

Here the last inequality follows from $`P\ge N/(2q)`$ and the definition of $h$. Equation (2) completes $x$ to $t$ using distinct multiples of $q$, a contradiction. Conversely, if the sublist does not exist then reducing any subset sum modulo $q$ rules out $t$. This proves the equivalence in Theorem 1.

## 4. Counting and classifying the exceptions

Start with the residue set $`S=\{0\}`$. For each successive nonzero residue $v$ of the list replace $S$ by $`S\cup(S+v)`$. Every step must strictly increase its size. Otherwise $S$ is invariant under addition by $v$, so contains the subgroup generated by $v$, which contains the forbidden residue. Since the final size is at most $q-1$, there are at most $q-2$ terms.

This bound is attained. Write $`t\equiv j\pmod q`$ with $`1\le j\le q-1`$. Adjoin to the $P$ multiples of $q$ any $j-1$ distinct numbers congruent to one and $q-1-j$ distinct numbers congruent to minus one. Enough numbers are available by (1). The sums of these signs fill $`[-(q-1-j),j-1]`$, missing precisely $j$ modulo $q$. This is the Alon–Freiman construction.

For equality the set must contain every multiple and the list must have length $q-2$. Each growth step is then exactly one, in every ordering. For $q\ge4$ any two terms $u,v$ can be put first, giving $`|\{0,u,v,u+v\}|=3`$. Since neither is zero this forces $`v=\pm u`$. For $q=3$ the list is a singleton. In either case the subgroup generated by $u$ has at least $q-1$ elements and hence order $q$. With $i$ positive signs, the unique missing residue is $`(i+1)u`$. This proves the classification, including sufficiency. For $q=2$ there are no exceptions.

## 5. The complementary cutoff

Assume $`t\ge2N+1`$ and put $`E=t-N-1`$, $`J=\lfloor t/2\rfloor-N`$. The part of $[E]$ above $N$ splits into pairs $`\{y,t-y\}`$ with $`N<y<t/2`$ and, for even $t$, the singleton $t/2$. There are $J$ parts. An avoiding set takes at most one member of each.

There is a set of size $P+J$. Start with the multiples of $q$ in $[N]$. In each pair take $y$ if $`q\mid y`$ and take $t-y$ otherwise. Include the singleton if present. All chosen numbers below $t/2$ are multiples of $q$. A representation of $t$ would need exactly one member at least $t/2$, and its complement is not a multiple of $q$ (including for the singleton, since $`q\nmid t`$). This proves avoidance.

Let $A$ now be any avoiding subset of $[E]$ with size at least $P+J$. Its first $N$ positions contain at least $P$ members. By Sections 2–4, they include all but at most $R$ multiples of $q$ and at most $q-2$ nonmultiples. At most $q-2$ of the $J$ parts are empty.

For $q=2$ this already proves the assertion. For $q\ge3$, suppose a nonmultiple $`x\le N`$ belongs to $A$. Consider the $2R$ integers

```math
N+12qR < y\le N+14qR,\qquad y\equiv x\pmod q.
```

All are below $t/2$ by (1). Each partner $t-y$ is forbidden, since $`(y-x)/q`$ is an integer in $`[12R,hP]`$ and (2) supplies $y-x$ from the small multiples. Thus at least $`2R-(q-2)\ge q-1`$ of the $y$ themselves belong to $A$.

Some $`1\le j\le q-1`$ satisfies $`jx\equiv t\pmod q`$, by the subgroup property. Choose $j$ distinct such $y$ in $A$ and let $w$ be their sum. Then

```math
t-w\ge t-(q-1)(N+14qR)\ge 12qR.
```

Again (2) supplies the positive integral remainder $`(t-w)/q`$ in units of $q$, a contradiction. Hence there is no such $x$. All $P$ small multiples must be present and every part must be occupied. This proves the complementary formula and finishes the proof.
