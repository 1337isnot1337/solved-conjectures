# The Erdős matching bound for matroid bases

[Problem and research thread](https://github.com/1337isnot1337/solved-conjectures/issues/2357) · [Several cores](COVERS.md) · [Matroid reduction](PROOF.md) · [Exact checks](check_endpoints.py)

**Theorem.** Let $`p\ge2`$, $`r\ge1`$ and $`n\ge pr-1`$. Among rank-$`r`$ matroids on $`n`$ elements without $`p`$ disjoint bases, the maximum number of bases is

```math
\max\left\{\binom{pr-1}{r},\ \binom nr-\binom{n-p+1}r\right\}.
```

The same formula gives the largest possible minimum number of bases of $`p`$ matroids of common rank on the same ground set, subject only to having no system of disjoint representatives, one basis of each matroid. For $`p\ge3`$ every maximizing **ordinary** basis family is one of the two Erdős families. For $`p=2`$ and $`n=2r`$ every threshold below ties.

This completes the comparison left open in the [matroid proof](PROOF.md). It is partial for [Erdős's equation (9)](https://users.renyi.hu/~p_erdos/1965-01.pdf#page=3), [Erdős problem 1020](https://www.erdosproblems.com/1020) and [ProofAtlas rank 319](https://www.proofatlas.ai/open-problems/#problem-erdos-matching-conjecture). An arbitrary matching-free family need not have the capacity obstruction we use here.

## Thresholds and the range to check

For $`1\le t\le r`$ put

```math
F_t(n)=\sum_{j=t}^r\binom{pt-1}j\binom{n-pt+1}{r-j}.
```

This counts the $`r`$-sets that meet a fixed core of size $`pt-1`$ at least $`t`$ times. By the [matroid union argument](PROOF.md#uniform-ordinary-and-rainbow-consequences), both optima equal the maximum of these counts, and every ordinary extremizer is a maximizing threshold family. In fact the upper bound below applies to **any** family for which some set $`U`$ satisfies $`p|B\cap U|>|U|`$ for every member $`B`$. Enlarge $`U`$ to size $`pt-1`$ with $`t=\lfloor |U|/p\rfloor+1`$ if the family is nonempty.

We show that only $`F_1`$ (star) and $`F_r`$ (clique) are needed. For $`r=1`$ this is immediate. Write $`n=pr-1+h`$. At $`h=0`$ the clique contains all sets and each intermediate threshold misses some, since at least $`r-t+1`$ vertices lie outside its core.

At $`h=\lceil p/2\rceil`$ we have

```math
F_1(n)=\sum_{\ell=h-p+1}^{h-1}\binom{pr-1+\ell}{r-1}
\ \ge\ (p-1)\binom{pr-1}{r-1}=\binom{pr-1}r .
```

Indeed the consecutive summands form a nondecreasing convex sequence by Pascal's identity, and the average index is $`h-p/2\ge0`$. Equivalently, pair opposite terms. For larger $`h`$ the star only grows. The [single-crossing inequality](PROOF.md#two-sizes-suffice-for-the-endpoint-comparison) says that once the star beats an intermediate threshold it continues to beat it. It therefore suffices to treat $`1\le h\le\lceil p/2\rceil`$.

When $`h\ge p-1`$ the [previous comparison](PROOF.md#exact-star-range-for-the-matroid-case) already gives a nonincreasing list. The first step is strict for $`p\ge3`$ and $`r\ge2`$ because its bound includes a positive term for two fewer old-core vertices, impossible at $`t=1`$. For $`p=2,h=1`$ complementation gives a tie at every threshold, since a set and its complement cannot both meet the threshold on an odd core and exactly one does. For $`p=2,h>1`$ the outside ratio in the previous comparison is strictly smaller than one.

## A normalization of consecutive differences

Assume henceforth $`p\ge3`$ and $`1\le h\le\min(p-2,\lceil p/2\rceil)`$. Set

```math
q=p-1,\quad u=1/q,\quad a=1-h/q,\quad V=(1+u)^q .
```

Then $`\max(u,1/2-u)\le a<1`$, in particular $`a\ge1/4`$. For $`1\le t<r`$ put $`s=r-t`$. When moving from threshold $`t`$ to $`t+1`$, add a block of $`p`$ elements to the core of size $`m=pt-1`$. There are $`N=p(s-1)+h\ge s`$ remaining elements. Exactly $`L=\binom mt\binom Ns>0`$ sets leave the family. The entering sets take $`t-b`$ old core elements, $`b+v`$ new ones and $`s-v`$ from the remainder, with $`b,v\ge1`$. Thus the ratio of gains to losses is

```math
R(t,s)=\sum_{\substack{b,v\ge1\\ b+v\le p}}\binom p{b+v}
\frac{\binom m{t-b}}{\binom mt}\frac{\binom N{s-v}}{\binom Ns}.
```

A binomial coefficient with negative lower index is zero. Write $`x_+=\max(x,0)`$ and define

```math
X_b(t)=\prod_{i=0}^{b-1}\frac{(t-i)_+}{t+iu},
\qquad P_v(s)=\prod_{i=1}^{v-1}\frac{(s-i)_+}{s-a+iu},
\qquad w_{bv}=\binom p{b+v}u^{b+v}.
```

The two binomial ratios are $`u^b X_b(t)`$ and $`u^v sP_v(s)/(s-a)`$ respectively, since $`m-t+1=qt`$ and $`N-s+1=q(s-a)`$. Both products are in $`[0,1]`$ and nondecreasing in their arguments. The sign of $`F_{t+1}-F_t=L(R-1)`$ is the sign of

```math
D(t,s)=(1-a/s)(R(t,s)-1)
=\sum_{b,v} w_{bv}X_b(t)P_v(s)-1+a/s .
```

At fixed $`s`$ this is nondecreasing in $`t`$. We will prove that at fixed $`t`$ it is strictly decreasing in positive integer $`s`$. This will force the signs of the consecutive differences to pass only from negative to positive, with at most one zero. In particular every interior value is strictly smaller than the larger endpoint.

## Controlling the change in the outside count

Put $`W_v=\sum_{b=1}^{p-v}w_{bv}`$ for $`1\le v\le p-1`$. Because $`X_b\le1`$ and each $`P_v`$ is nondecreasing, it suffices to prove

```math
s(s+1)\sum_v W_v\big(P_v(s+1)-P_v(s)\big)\lt a. \tag{1}
```

For $`s=1`$ only $`v=2`$ contributes, giving $`2W_2/(2-a+u)`$. Since $`\binom pj u^j\le1/j!`$ for $`j\ge3`$ (the first three factors give $`(1+u)(1-u)\le1`$),

```math
W_2\le\sum_{j=3}^{\infty}1/j!\le 2/9.
```

Also $`a(2-a+u)\ge 1/2`$. Indeed for $`a\le1/2`$ use $`u\ge1/2-a`$ and minimize $`a(5/2-2a)`$ on $`[1/4,1/2]`$. For larger $`a`$ use $`a(2-a)\ge3/4`$. This proves (1) at one.

For $`s\ge2`$ telescope the product $`P_v`$. The change of its factor indexed by $`i\ge1`$ is at most

```math
\frac{i(1+u)-a}{(s-a+iu)(s+1-a+iu)} .
```

This is the exact difference before truncation at zero. The other factors are at most one. Replace $`iu`$ in both denominators by $`u`$. Since $`a\ge u`$, each of $`s/(s-a+u)`$ and $`(s+1)/(s+1-a+u)`$ is nonincreasing in $`s`$. The left side of (1) is therefore at most

```math
\frac{6(B-aA)}{(2-a+u)(3-a+u)},\qquad
A=\sum_v(v-1)W_v,\qquad B=(1+u)\sum_v\binom v2 W_v .
```

The needed binomial sums are

```math
\begin{aligned}
A&=\sum_{j=2}^p\binom pj u^j \binom{j-1}2=V/2-1,
\\ B&=(1+u)\sum_{j=2}^p\binom pj u^j \binom j3=(1-u)V/6 .
\end{aligned}
```

For the first identity use $`\binom{j-1}2=\binom j2-j+1`$ and subtract the extra constant term. The second uses the third binomial moment. Substituting reduces the desired weak inequality to

```math
(3a-1+u)V\ge a(a-u)(5-a+u). \tag{2}
```

The left side minus the right is concave in $`a`$ on this interval, with second derivative $`6a-10-4u<0`$. At $`a=1`$ the left side is at least four by $`V\ge2`$, and the right side is at most four. At the lower endpoint, if $`u\ge1/4`$ then $`a=u`$ and (2) is immediate. Otherwise $`a=1/2-u`$ and $`3a-1+u=a-u`$. Now

```math
a(5-a+u)=(1/2-u)(9/2+2u)\le9/4
\lt V ,
```

where $`V\ge 2+(1-u)/2`$ by the binomial expansion. Thus (2) is strict except possibly for $`a=u=1/4`$. In this case $`p=5`$ and $`W_3>0`$. For $`s\ge2`$ the two factors of $`P_3`$ are strictly below one at both arguments and increase strictly, so the bound by the sum of their changes is strict. This proves (1) in every case and completes the proof.

## Audit and scope, 14 December 2026

Erdős uses the number of edges **forcing** a matching, one more than the extremal size here. In [Frankl, Lu, Ma and Wu, Conjecture 1.1](https://arxiv.org/pdf/2602.19230) the upper bound on the matching number is $`p-1`$. The [prior matroid proof on main](https://github.com/1337isnot1337/solved-conjectures/blob/e2797d5ca2d5ead2a621aa9c90395b6892a8b8ef/results/erdos-matching-matroid-bases/PROOF.md) supplies the reduction and the comparison for long ground sets. The new step is (1), which orders the normalized comparisons throughout the transition range. The cases $`p=1`$ or rank one in the listed question follow directly by counting. The ordinary extremizer statement concerns equality as a family of bases. The rainbow assertion concerns the value of the minimum only.

I checked the original statement, [the forum](https://www.erdosproblems.com/forum/thread/1020), the [four-uniform claim](https://www.erdosproblems.com/forum/thread/1020/proof-claims), [Chi, Sun and Wang](https://arxiv.org/abs/2610.16203) for each fixed rank with sufficiently large matching size, and [Bence-Muk](https://arxiv.org/abs/2612.18564) for three disjoint sets at sufficiently large rank. The cited bounds did not cover the full parameter range at the time of this audit. Rasmus Hjulskov’s [Lean theorem](https://github.com/rasmushjulskov/erdos-matching-conjecture/blob/ea93ec7369cd69b7a527b2a4f7c30b320c037902/proof/Statements.lean#L11-L18) gives the extremal value for ordinary uniform families in the full parameter range. In addition to the [claim search](https://github.com/1337isnot1337/solved-conjectures/issues/2357#issuecomment-7717241328), searches included intermediate Frankl families, hypergeometric tails, matroid bases and disjoint representatives. No identical all-parameter comparison surfaced. This bounded search does not establish priority.

Run `python3 -I -B -O results/erdos-matching-matroid-bases/check_endpoints.py` from the root. The script checks 2,520 threshold lists with $`2\le p\le16`$, $`1\le r\le14`$ and $`0\le h\le p+2`$, including 129 comparisons with direct enumeration of subsets. It tests the normalization and binomial moments for 69 parameter pairs, including $`(p,h)=(5,3)`$, where (2) is an equality. The tests are finite arithmetic cross-checks of a written proof.

OpenAI Codex under Cinna Davis’s direction. Author checks and an [internal review by a second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2470#issuecomment-7718646157). No external refereeing. The [Lean formalization](FORMALIZATION.md) covers these theorems.
