# The third term after a fixed block of powers of two

OpenAI Codex and Cinna Davis, 27 December 2026

Let $`d\ge2`$ be fixed. As in the [two-term expansion](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/CORRECTIONS.md), a set $`Y`$ of positive integers is admissible if no member is a sum of distinct smaller members plus a remainder in $`[0,d-1]`$. Allow the empty sum in this exclusion. Let $`R_d(N)`$ be the supremum of $`w(Y)=\sum_{y\in Y}1/y`$ over admissible sets of minimum at least $`N`$.

For $`d=2^s`$ this describes the reciprocal sum after the first $`s`$ powers of two. Their own weight is $`2-2/d`$, and they supply every remainder in $`[0,d-1]`$. The limit below is for $`N`$ tending to infinity. It leaves [Yang's numerical threshold](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=19) and [the unrestricted supremum](https://www.erdosproblems.com/876) open.

Put $`D=d-1`$, choose the unique $`k`$ maximizing $`\log(k+1)/(D+k)`$, and write
```math
 q=D+k,\qquad C_d=\frac{\log(k+1)}q,\qquad
 c=\frac{k(k+2)}{2q},\qquad m=\lceil k/2\rceil .
```
Define
```math
 B_k=\log\frac{cm}{k+1}+\gamma-1-\frac{k+1}{k}(H_m-1),
 \qquad H_m=\sum_{j=1}^m\frac1j .
```
Here $`\gamma`$ is Euler's constant.

**Theorem.** For every fixed $`d\ge2`$,
```math
 R_d(N)=C_d+\frac{b_1}N+
    \frac{2}{(k+2)N}\left(\log N-\log\log N+B_k\right)+o(1/N),
 \qquad
 b_1=\frac k2+\frac{k}{2(k+1)}+\frac D{q(k+1)} .
 \tag{1}
```
With minimum prescribed to equal $`N`$, replace $`b_1`$ by the coefficient $`b_r`$ of [the endpoint calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PRICES.md) for $`r=N\bmod q`$ if $`r=0,1`$ or if $`d=2`$. For all other residues the known gap below $`C_d`$ applies.

There is an exact statement about the beginning of any continuation $`Y`$ with minimum $`n\ge N`$ and $`R_d(N)-w(Y)=o(1/N)`$. For large $`N`$,
```math
 n\equiv1\pmod q,\qquad n=N+o(N/\log N),
```
and the terms through $`U_0=(k+1)n+D+q\binom{k+1}{2}`$ are precisely
```math
 n,n+q,n+2q,\ldots,U_0-q.
 \tag{2}
```
The later terms have the following limiting counts for each fixed positive integer $`i`$ and each $`0\lt\epsilon\lt1/2`$,
```math
 |Y\cap[(i-\epsilon)cn^2,(i+\epsilon)cn^2]|
 =\frac{kn}{q}\left(\min\left(1,\frac{(k+1)i/m-1}{k}\right)+o(1)\right).
 \tag{3}
```
Thus the first $`m-1`$ translated layers occupy a smaller fraction than the subsequent ones. Their sizes are chosen by a discrete maximization, which accounts for the harmonic number in $`B_k`$.

## 1. Construction

Start with a permitted minimum $`n`$, and take the reference set $`A`$ attaining the coefficient $`b_r`$ in the endpoint calculation, with $`r=n\bmod q`$. All its terms lie in $`[n,(k+1)n+O_d(1)]`$. It differs in $`O_d(1)`$ places from
```math
 P=\bigcup_{j=1}^k \{x\in[jn,(j+1)n):x\equiv 1+j(r-1)\pmod q\}.
```
Put $`\ell=\log n`$, $`\omega=(k+1)/m`$ and choose
```math
 b=\left\lfloor \frac{cn}{\omega\ell}\right\rfloor,\qquad
 U=\sum_{x\in A}x+D+\lceil b\omega n\rceil+1 .
```
For $`1\le i\le b`$, take $`P_i'`$ to consist of the terms of $`P`$ at most $`i\omega n`$, discarding all terms within $`\sqrt n`$ of either endpoint of their model interval. Use
```math
 Y=A\ \cup\ \bigcup_{i=1}^b(iU+P_i').
```
This varies the translated layers in the [construction for two logarithmic terms](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/CORRECTIONS.md). The original use of translated layers without a prescribed prefix appears in [*Two correction terms for the reciprocal sum of a sum-free sequence*, Section 3](https://github.com/TenLights-Nanxiao/sum-free-reciprocals/blob/4aa3f490c6a16ff2c79a44d4499ffa2f68de6e4b/paper.typ).

To check admissibility, suppose a target has a forbidden representation. A target in $`A`$ is already impossible. The layer indices used to reach a positive layer total at most $`b`$. Thus the model parts of the positive-layer summands total at most $`b\omega n`$. Together with all the summands from $`A`$ and the allowed remainder this is less than $`U`$. There is no carry, and the layer indices must sum to the index of the target. On removing the multiples of $`U`$ from the equality, there is at least one projected positive-layer summand. If this is the only summand of either kind, it comes from the very same layer as the target. Spacing in that layer rules out the representation.

Otherwise the projected equality uses at least two summands. Their number is at most $`k`$ since each is at least $`n`$ and the projected target is less than $`(k+1)n`$. Allowing repetitions after projection poses no difficulty. Number the projected positive-layer summands $`1,\ldots,j`$. Increase the $`l`$th one by $`l tq`$ and increase the projected target by $`(1+\cdots+j)tq`$, leaving the summands already in $`A`$ unchanged. For bounded positive integer $`t`$ all moved positions remain in their respective model intervals and residues. Each missing position in $`A`$ excludes at most one $`t`$ per moved variable, and each possible collision between two summands excludes at most one $`t`$ since the moving slopes are distinct and nonzero. The original unmoved summands were distinct. Thus some $`t=O_d(1)`$ gives a representation of a term of $`A`$ by distinct smaller members of $`A`$ and the same remainder. This is impossible.

For $`W=kn/q+O(1)`$,
```math
 |P_i'|=W\alpha_i+O_d(\sqrt n),\qquad
 \alpha_i=\min(1,(i\omega-1)/k),\qquad
 U=cn^2(1+1/\ell)+O_d(n).
```
Summing the positive layers gives
```math
 \begin{aligned}
 \frac{(k+2)n}2\, w(Y\setminus A)
 &=\frac{cn^2}U\sum_{i=1}^b\frac{\alpha_i}{i}+o(1)
 \\ &=\ell-\log\ell+\log(c/\omega)+\gamma-1
      -\frac{k+1}{k}(H_m-1)+o(1).
 \end{aligned}
```
Indeed the trimming costs $`O_d(\ell/\sqrt n)`$ in these units, and replacing $`iU+x`$ by $`iU`$ costs $`O_d(1/n)`$ by summing $`i^{-2}`$. The finite sum of $`(1-\alpha_i)/i`$ through $`m`$ is $`(k+1)(H_m-1)/k`$. Adding the contribution from $`A`$ proves the required lower bound at each permitted minimum. For (1) take the first $`n\ge N`$ of residue 1.

## 2. Upper bound and equality

It suffices to work with finite sets within $`o(1/N)`$ of the relevant supremum. An infinite set may be truncated with error at most $`1/N^2`$ while retaining all points through $`N^3`$, which suffices also for the structural conclusions. Write $`n`$ for the actual minimum and $`A`$ for the terms through the initial cutoff used in the [endpoint calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PRICES.md), with $`Z`$ the remaining terms. By Sections 2–3 of the two-term expansion, the minimum is in a permitted residue, $`n=N+O_d(N/\log N)`$, and $`A`$ differs from the model $`P`$ in only $`O_d(1)`$ positions. This applies also to the prescribed permitted minimum since its lower bound has the same two logarithmic terms.

The endpoint calculation and the [upper bound for the translated layers](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROFILE.md) give
```math
 w(A)\le C_d+\frac{b_r+o(1)}n,\qquad
 w(Z)\le\frac{2}{(k+2)n}\left(\log n-\log\log n+B_k+o(1)\right).
 \tag{4}
```
Indeed the scaling factor $`L`$ there equals $`(k+2)n/2+O_d(1)`$. This proves the expansion for the prescribed minimum. Since $`b_r`$ is strictly largest for $`r=1`$ and the right side with that coefficient is eventually decreasing, (1) follows as well. Near equality for the minimum-at-least problem forces $`r=1`$ and $`n-N=o(N/\log N)`$, since on $`[N,2N]`$ the derivative of $`(\log n-\log\log n)/n`$ has magnitude comparable to $`(\log N)/N^2`$. Both estimates (4) must be equalities to within $`o(1/n)`$. The equality conclusion for the translated layers gives (3) since the scale $`Q`$ there is $`cn^2+O(n)`$. One can sandwich the indicated interval using two fixed radii on either side of $`\epsilon`$.

## 3. Recovering every term in the initial progression

It remains to justify (2) in the equality case of (4) with $`r=1`$. We use the counts in Sections 2 and 4.1 of the endpoint calculation. All charges are now in units $`n w`$.

When $`k=2`$, writing $`h,l,l_0`$ as in that calculation, the net gain is at most
```math
 -h+l/4+(2h-l_0)/3+o(1)
 \le-(h+l_0)/12+o(1),
```
because $`l-l_0\le h`$. Thus $`h=l_0=l=0`$ for large $`n`$. When $`k\ge3`$, the analogous upper bound is $`-h/(k+1)+o(1)`$, so again $`h=0`$. All remaining losses of whole positions must vanish as each would cost at least $`1/(k+1)+o(1)`$. In particular, all the first terms $`n+qu`$ for bounded $`u\ge0`$ are present. The only possible extra positions at or above $`(k+1)n`$ have form
```math
 Z_u=(k+1)n+D+qu .
```
All nonnegative indices $`u\ge\binom{k+1}2`$ in the bounded range are excluded by the first $`k`$ progression terms, another such term and the remainder $`D`$. Thus the required $`\binom{k+1}2`$ extras are exactly those in (2). Immediately below $`(k+1)n`$, all progression terms within $`o(n)`$ of this endpoint are also present since there are no shifts of residue there. More precisely, no sequence of missing positions can have distance $`o(n)`$ from this endpoint, since any such omission incurs the same positive charge.

For $`k\ge3`$, the endpoint table still allows shifts by one near $`2n`$ or $`kn`$. A shifted term of residue 2 near $`2n`$ has form $`y=2n+qu`$ with $`u=o(n)`$. For $`u\gt0`$ it would be $`n+(n+qu)`$, with the second term present since all losses have vanished. For $`u\le0`$ add the first $`k-1`$ progression terms and $`D`$. The result is $`Z_{u+\binom{k-1}2}`$, a present term, again impossible. A shifted term of residue 0 near $`kn`$ has form $`y=kn+D+qu`$ with $`u=o(n)`$. For $`u\ge\binom{k}2`$ it is the sum of the first $`k-1`$ progression terms, a further first-row term and $`D`$. For smaller $`u`$, $`y+n=Z_u`$ is a present term. This rules out all shifts and proves (2).
