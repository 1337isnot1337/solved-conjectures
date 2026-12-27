# Reciprocal weight beyond an arbitrary fixed prefix

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

For [Erdős problem 876](https://www.erdosproblems.com/876), write $`w(A)=\sum_{a\in A}1/a`$. A set of positive integers is admissible if no member is a sum of distinct smaller members. How much weight can be added above a fixed finite admissible set $`P`$ if the next term goes to infinity?

Write $`B=\Sigma(P)`$ for the subset sums of $`P`$, including zero, and $`S=\max B`$. We allow $`P`$ to be empty. In fact take **any** finite $`B`$ of nonnegative integers containing zero. Call $`Y`$ legal if no element is a sum of distinct smaller elements of $`Y`$ plus $`b\in B`$. Allow the empty sum. Above $`S`$ this gives exactly the condition for appending $`Y`$ to $`P`$ in the original setting. Put
```math
 R_B(N)=\sup_{Y\subset[N,\infty)\ {\rm legal}}w(Y),\qquad
 H_B=\lim_{N\to\infty}R_B(N).
```
We can use finite sets in these suprema by truncation. The sparse bound in [Section 2 of the interval case](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md) gives a common finite bound, and $`R_B`$ is nonincreasing. Also $`H_B\ge\log 2/(S+1)`$ by using one residue modulo $`S+1`$ in $`[N,2N)`$.

## 1. An interval formula with residue classes

Fix an integer $`C\ge2`$. Choose an integer $`q\ge1`$. For each $`r\in\mathbb Z/q\mathbb Z`$ take a finite union $`U_r`$ of open intervals with rational endpoints in $`[1,C]`$. Empty unions are allowed. Test the following condition for $`1\le h\le C`$, $`b\in B`$, excluding $`(h,b)=(1,0)`$.

* For $`x_j\in U_{r_j}`$, the sum $`x_1+\cdots+x_h`$ must be outside $`U_{r_1+\cdots+r_h+b}`$.

Repetitions are allowed in the test. The integer $`b`$ affects only the residue. Intersections of open intervals decide all the tests by rational arithmetic. Call a passing family a pattern and write
```math
 I(U)=\frac1q\sum_r \int_{U_r}\frac{dx}{x}.
```

**Theorem.** For every such $`B,C`$,
```math
 H_B(C):=\lim_{M\to\infty}
 \max_{Y\subset[M,CM)\ {\rm legal}} w(Y)
 =\sup_{q,U} I(U).
 \tag{1}
```
Here and below $`M,N`$ are integers. Furthermore
```math
 H_B(C)\le H_B\le H_B(C)+
 \frac{2\log(C+1)+4+\log 10}{C+1}.
 \tag{2}
```
Both $`H_B(C)`$ and $`H_B`$ can be approximated with a guaranteed error by a finite procedure. Thus we can use every fixed prefix, including those with gaps in the subset sums. No efficiency bound is intended.

The two parts of (1) are different. For the lower bound take all $`n`$ with $`n/M\in U_{n\bmod q}`$ more than $`S/M`$ from the complement of that open set. For large $`M`$ no empty sum can reach a term. A forbidden relation $`n=\sum_j n_j+b`$ would put $`(n-b)/M`$ into the same open set as $`n/M`$, contrary to the test. There are at most $`C`$ summands and the argument even excludes repeated summands. Riemann summation gives weight $`I(U)+O_{U,B,C}(1/M)`$, since there are finitely many intervals, each residue has spacing $`q/M`$ on the rescaled axis and $`1/x`$ has bounded derivative there.

The [compact limit argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/SPECTRUM.md) proves the reverse bound on the limsup and gives the finite procedure for a fixed window. In particular no convergence rate for a Fourier expansion is assumed. A separate constraint in that argument handles pairs at differences in $`B`$. Merely treating two or more summands by a removal lemma would leave this constraint unchecked.

For (2) the first inequality follows by inclusion. In any $`Y`$ starting at $`N`$, take the $`C`$th term $`M`$ if there is one. Earlier terms contribute at most $`C/N`$. Write $`z_i`$ for the $`i`$th term at or above $`CM`$. The first $`C`$ terms have sum at most $`CM`$, so translating $`\{z_1,\dots,z_i\}`$ by their successive partial sums, starting at zero, gives $`(C+1)i`$ distinct integers in $`[CM,z_i+CM]`$. In fact the first $`C`$ terms have sum strictly below $`CM`$, so $`z_i\ge(C+1)i`$. Apply the [sparse bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md) with $`C+1`$. If there are fewer than $`C`$ terms the total is at most $`C/N`$. Letting $`N`$ grow proves (2). The error in (2) tends effectively to zero.

For $`B=[0,d-1]\cap\mathbb Z`$ the [sharp limit](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md) identifies a maximizing pattern for the unrestricted range of $`C`$. Take $`q=d-1+k`$, $`U_{1\bmod q}=(1,k+1)`$ and all other sets empty, where $`k`$ maximizes $`\log(k+1)/(d-1+k)`$.

## 2. Every individual positive pattern can be beaten

The following holds regardless of whether a pattern is extremal. If $`I(U)>0`$, there is $`c>0`$ such that for all sufficiently large $`N`$,
```math
 R_B(N)\ge I(U)+c\,\frac{\log N}N.
 \tag{3}
```
Use the set $`A`$ constructed for the lower bound of (1) at $`M=N`$. In particular $`|A|\ge NI(U)/2`$ for large $`N`$. Put
```math
 Q=1+S+\sum_{a\in A}a+CN^2,\qquad
 Y=\bigcup_{j=0}^N(jQ+A).
```
In a representation of $`jQ+a`$ the sum of the layer indices cannot exceed $`j`$. Thus there are at most $`N`$ summands from positive layers. The terms from layer zero are distinct. Their sum plus all the offsets from positive layers and the remainder is strictly less than $`Q`$. Hence the layer indices sum to exactly $`j`$. Projecting to the offsets would give a forbidden representation in $`A`$ even allowing repetitions, unless there is a single summand with remainder zero. That summand would be the target itself. Therefore $`Y`$ is legal. Since $`Q=O_{B,C}(N^2)`$, the positive layers contribute at least
```math
 \sum_{j=1}^N\frac{|A|}{jQ+CN}\gg_{B,C,I(U)}\frac{\log N}{N}.
```
This dominates the discretization error. This use of translated layers is related to [the construction for a prescribed minimum](https://github.com/TenLights-Nanxiao/sum-free-reciprocals/blob/4aa3f490c6a16ff2c79a44d4499ffa2f68de6e4b/paper.typ). Here the exclusion with repetitions already holds in the entire starting set.

## 3. What this gives for attainment

Let $`R`$ be the supremum of $`w`$ over admissible sets. [Levine and O’Sullivan, p. 24](https://matwbn.icm.edu.pl/ksiazki/aa/aa34/aa3412.pdf#page=9) ask which sets attain it, if any. Product compactness alone is insufficient. The sets $`[N,2N)\cap\mathbb Z`$ tend pointwise to the empty set and have weights tending to $`\log2`$. At every finite $`P`$ a similar example uses the progression after $`P`$ from the introduction. The continuity hypothesis of [Riblet and Schehr, Theorem 6.3](https://arxiv.org/pdf/2505.20851v2#page=15) therefore fails here. Their Theorem 6.2 concerns the equation $`x+y=z`$ and the remark on [page 14](https://arxiv.org/pdf/2505.20851v2#page=14) does not supply this continuity.

At an **infinite** admissible set the weight is continuous relative to the admissible sets. Indeed, fix its first $`r`$ terms of sum $`T`$. Every admissible set with those first terms has weight above $`T`$ at most $`(2\log(r+1)+4+\log10)/(r+1)`$, by the same translates and sparse bound as in (2). The terms through $`T`$ eventually agree under pointwise convergence.

Consequently if $`R`$ is not attained, every pointwise convergent maximizing sequence has a finite limit $`P`$, and with $`B=\Sigma(P)`$ it satisfies
```math
 R=w(P)+H_B,\qquad R_B(S+1)=H_B.
 \tag{4}
```
Indeed the admissible sets form a closed class, since a violation has finitely many witnesses. Subsequences converging pointwise exist by diagonal selection. Any extra terms outside the finite limit must escape every fixed interval. This gives $`R\le w(P)+H_B`$, and the reverse follows by appending legal sets above $`S`$. This also gives the second equality.

By (3), **for this $`P`$ no finite pattern on any bounded window can have value $`H_B`$**. More quantitatively, along patterns approaching $`H_B`$ with bounded $`C`$, the periods or total number of intervals must be unbounded. Otherwise the error bound in the lower construction of (1) is uniform, since trimming any one component loses only $`O_{B,C,q}(1/N)`$ and the quadrature bound per interval is uniform. The gain in (3) is uniform once $`I(U)\ge H_B/2`$. Fixing a sufficiently large $`N`$ and then taking the supremum contradicts (4). In particular an escaping limit cannot consist just of consecutive powers of two starting at 1, even the empty prefix.

The missing step is to exclude (4) for every finite prefix. The finite approximation in (1) has no bound on the complexity of patterns needed as the requested error tends to zero. This leaves attainment, the unrestricted value and [Yang’s numerical threshold](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=19) open here.
