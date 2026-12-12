# Vanishing upper gaps for almost every base up to 1.543689…

## Statement

For $`1\lt q\lt2`$, put $`R=1/(q-1)`$ and

```math
P_m=\left\{\sum_{i=0}^{m-1}a_iq^i:a_i\in\{0,1\}\right\},
\qquad X=\bigcup_{m\ge0}P_m .
```

Write $`L_1(q)`$ for the limit superior of consecutive gaps between the distinct points of $`X`$ in increasing order. Let $`\kappa=1.543689\ldots`$ be the positive root of $`q^3(q-1)=2`$.

**Theorem.** For Lebesgue-almost every $`q\in[\sqrt2,\kappa]`$, we have $`L_1(q)=0`$. For each such base with vanishing upper gaps, **every** point in $`(0,R)`$ has a universal binary expansion in base $`q`$, one containing every finite binary word.

The expansion consequence follows from [Baker, Theorem 2.4](https://arxiv.org/pdf/1212.1349v2#page=4). The quantifiers matter. For each base, the existence of universal expansions for almost every point is an earlier result of [Sidorov, Theorem 1.4](https://arxiv.org/pdf/math/0209247#page=3). Our exceptional null set is in the base. The proof below gives a countable union of sets of Hausdorff dimension less than one. It gives no strict dimension bound on the whole union.

Together with [the square-Pisot case and Feng's theorem](square-pisot.md), this gives the almost-everywhere conclusion on $`(1,\kappa)`$. [Komornik's question](https://arxiv.org/pdf/1103.4508v1#page=14) concerns **every** non-Pisot base below the golden ratio. This is a partial result.

The proof has two parts. A small signed sum with separated support after its leading two terms can be used at an arbitrary large gap. The free digits keep two remainders in the interior simultaneously. A parameter estimate then gives the required small signed sums.

## 1. A criterion using sparse signed digits

Fix $`\sqrt2\le q\le\kappa`$. Call a finite word $`e_1,\ldots,e_n`$ with letters in $`\{-1,0,1\}`$ sparse if any two nonzero positions differ by at least four. Write

```math
r_n=q^n(q-1)-\sum_{i=1}^n e_i q^{n-i}.
```

**Criterion.** If sparse words give arbitrarily small nonzero $`|r_n|`$, then $`L_1(q)=0`$.

First, $`P_m`$ has endpoints 0 and $`R(q^m-1)`$, and gaps at most one. Induct by taking its union with a translate by $`q^m`$ and using $`R(q^m-1)\ge q^m-1`$. In the finite sets $`P_m`$ let $`D(H)`$ be the supremum of the gaps with both endpoints at distance at least $`H`$ from both ends of their set. Allow all $`m`$ here. Then $`D=\lim_{H\to\infty}D(H)`$ exists and $`1\ge D\ge L_1(q)`$. Indeed any consecutive pair of $`X`$ occurs in every sufficiently long finite set. We prove $`D=0`$.

### Centering the two remainders

For $`x\in[0,R]`$ a binary digit $`a`$ sends $`x`$ to $`qx-a`$. In centered coordinates $`y=2x-R`$ the two choices are $`qy+1`$ and $`qy-1`$. Define

```math
B=\frac{q^{-1}}{1-q^{-4}},\qquad
R-B>1>\frac{q^2}{q+1}.
```

Indeed the first inequality is equivalent to $`q^4\lt q^2+q+2`$, which follows from $`q^4\le q^3+2`$ and $`q^2\lt q+1`$. Fix $`\eta>0`$ so small that $`R-B>1+\eta`$. Choose $`u`$ with

```math
\frac1{q+1}\lt u\lt\frac{R-B-\eta}{q^2}.
```

Starting from any $`x`$ in a fixed compact subinterval of $`(0,R)`$, a bounded number of digits suffices to reach $`|y|\le u`$. At each step choose the sign so the new absolute value is $`\lvert q\lvert y\rvert-1\rvert`$. On $`u\le z\lt R`$ one has $`|qz-1|\lt z`$, with a uniform decrease up to the largest initial absolute value.

From such a centered position take two paths, starting with 10 and 01 respectively. Their binary prefix sums differ by $`q-1`$. The mean of their two centered coordinates becomes $`Y_0=q^2 y`$. At step $`i`$ of the signed word choose binary digits $`a_i,b_i`$ with $`a_i-b_i=-e_i`$. Where $`e_i\ne0`$ the new centered mean is $`Y_i=qY_{i-1}`$. Where $`e_i=0`$ the common digit gives a choice of $`Y_i=qY_{i-1}\pm1`$.

Put $`B_i=\sum_{j=i+1}^n |e_j|q^{i-j}`$. Sparsity gives $`B_i\le B`$, and $`qB_{i-1}=|e_i|+B_i`$. We can maintain

```math
|Y_i|\le R-\eta-B_i.
```

This holds initially by the choice of $`u`$. At a nonzero digit use $`qR=R+1`$ and the recurrence for $`B_i`$. At zero choose the sign giving the smaller absolute value, at most $`\max(1,q|Y_{i-1}|-1)`$. This works since $`R-\eta-B_i>1`$. At the end the uncentered remainders differ in absolute value by $`|r_n|`$, and their mean is $`(R+Y_n)/2`$. Thus for $`|r_n|\lt\eta/2`$ both belong to $`[\eta/4,R-\eta/4]`$.

### Applying the word at a large gap

Suppose $`D>0`$. Fix $`h>0`$ with $`R-2h>1`$ and let $`K`$ be the bound on the number of centering digits for $`[h,R-h]`$. Take sparse words with $`0\lt |r_n|\to0`$. For each choose the largest integer $`N`$ such that

```math
q^{N+K}|r_n|\le D/2.
```

Thus $`N\to\infty`$. Put $`s=N+K+2+n`$. For this word take a gap of $`P_m`$ of length $`g`$ tending to $`D`$, with midpoint $`z`$ so far from both ends that $`m\ge s`$ and

```math
h\le z/q^s\le \max P_{m-s}+R-h .
```

This is possible by taking gaps approximating $`D(H)`$ with $`H`$ sufficiently large compared to $`q^s`$. The unit gap bound gives $`p\in P_{m-s}`$ with $`x=z/q^s-p\in[h,R-h]`$.

Use $`j\le K`$ centering digits and then the two paths just constructed. This leaves $`l=N+K-j`$ places. Each path, including the original high digits of $`p`$, gives a translate of $`P_l`$ in $`P_m`$. Subtracting its translation from $`z`$ gives $`q^l`$ times the corresponding uncentered remainder. Thus in $`P_l`$ there are two empty open intervals of length $`g`$, with centers in $`q^l[\eta/4,R-\eta/4]`$, separated by

```math
D/(2q^{K+1})\lt q^l |r_n|\le D/2.
```

Eventually $`g>D/2`$. The intervals overlap, giving an empty interval of length greater than $`g+D/(2q^{K+1})`$. Its distance from both ends of $`P_l`$ tends to infinity. Since gaps are at most one, the enclosing consecutive pair also recedes from both ends. This contradicts the definition of $`D`$ and proves the criterion.

## 2. Sparse remainders as functions of the parameter

Put $`c=(q+q^{-2})^{-1}`$ and start at $`r_0=q-1`$. At each block boundary with current remainder $`r`$ take

```math
\begin{array}{c|c|c}
\text{condition}&\text{digits}&\text{next remainder}\\ \hline
|r|\le c&0& qr
\\ |r|>c&\mathop{\mathrm{sgn}}(r),0,0,0&q^3(qr-\mathop{\mathrm{sgn}}(r)).
\end{array}
```

Every resulting word is sparse. After $`n`$ individual digits the remainder has the form in the criterion. All remainders satisfy $`|r_n|\le qc\lt 4/5`$. Indeed $`q-1\le qc`$ since $`q^3(2-q)\ge q-1`$ in this interval. The inner branch preserves the bound. In the outer branch the first step, up to sign, ranges between $`qc-1=-c/q^2`$ and $`q^2c-1\le c/q^2`$. The latter inequality is $`q^3(q-1)\le2`$. The three zeros now preserve the bound. Here $`q^3\lt4`$ follows from $`\kappa\lt 31/20`$.

### Expansion in the parameter

On an interval with fixed digits, derivatives with respect to $`q`$ satisfy

```math
r_{n+1}'=q r_n'+r_n,\qquad
r_n'\ge \tfrac14 q^{n-1}\quad(n\ge1).
```

For the lower bound, if the first digit is zero then $`r_1'=2q`$. Otherwise $`q>3/2`$ because $`c`$ is decreasing and $`c(3/2)>1/2`$, and $`r_1'=2q-1`$. In both cases $`r_1'-(4/5)R>1/4`$. Iterate the recurrence with $`r_i\ge-4/5`$.

All parameter endpoints where a branch equality occurs can be set aside, as can parameters at which a remainder is zero. They form a countable set by the polynomial formula for fixed digits and the rational formula for $`c`$. No such equality is an identity, by the leading term. It remains to show that for each $`0\lt\epsilon\lt1`$ the set on which every block boundary has $`|r_n|\ge\epsilon`$ has Hausdorff dimension less than one.

### Intervals avoiding the hole

Work in a short parameter interval with left endpoint $`a\ge\sqrt2`$. Fix a small $`\tau>0`$ and take its right endpoint at most $`(1+\tau/2)a`$. Write $`b=(1+\tau)a\lt2`$. At all sufficiently large digit depths the derivative estimate gives

```math
0\lt r_{i+1}'\le b r_i'
```

at each step inside a branch. Also $`r_i'>|c'|`$ there. Split into finitely many initial intervals at a block boundary beyond this depth, with fixed preceding digits, fixed sign of the remainder, and all hole constraints so far. These are finite partitions up to discarded points since the conditions use finitely many polynomial inequalities after clearing positive denominators.

Let $`I`$ be such a surviving interval at a block boundary of depth $`n`$, with $`W`$ the length of $`r_n(I)`$. In passing one more block, it splits at most once between the inner and outer branches since the sign is fixed and $`r_n'>|c'|`$. Discard the points where the new remainder has absolute value less than $`\epsilon`$ and separate the two signs. The inner branch gives at most one child and the outer at most two. Each child is an interval by monotonicity. Isolated endpoints throughout the construction may be discarded as a countable set.

For child $`i`$ with block length $`d_i\in\{1,4\}`$ let $`W_i`$ denote its width measured by $`r_n`$, and $`V_i`$ its width measured by $`r_{n+d_i}`$. Then

```math
V_i\le b^{d_i}W_i,\qquad \sum_i W_i\le W.
```

If both outer children occur, their intervening discarded interval has width at least $`2\epsilon/b^4`$ in the old coordinate, by the same derivative comparison. As $`W\le2`$, then $`\sum_i W_i\le(1-\epsilon/16)W`$.

### A contracting sum of lengths

Give the parent weight $`a^{-tn}W^s`$, with $`0\lt s\lt t\lt1`$. By Hölder's inequality the sum of the children's weights divided by this weight is at most

```math
\begin{aligned}
\sum_i a^{-td_i}(V_i/W)^s
&\le 2^{4(1-t)}(1+\tau)^4 \sum_i (a^{-d_i})^{1-s}(W_i/W)^s
\\ &\le 2^{4(1-t)}(1+\tau)^4
\left(\sum_i a^{-d_i}\right)^{1-s}
\left(\sum_i W_i/W\right)^s .
\end{aligned}
```

With at most one outer child the first sum inside parentheses is at most $`1/\sqrt2+1/4\lt1`$. With two outer children it is at most $`1/\sqrt2+1/2`$, but the last sum is at most $`1-\epsilon/16`$. First choose $`s`$ close enough to one that the product of the last two factors is uniformly less than one in both cases. Then choose $`t`$ closer to one and $`\tau`$ sufficiently small to keep the entire bound strictly below one. Finitely many such short parameter intervals cover the range.

After each block the total weight therefore decreases geometrically. The derivative bound gives $`|I|\le 8a^{-n}W`$, so $`|I|^t`$ is at most a constant times the assigned weight since $`W\le2`$ and $`t>s`$. These intervals form covers with mesh tending to zero. Thus the surviving set has Hausdorff dimension at most $`t\lt1`$.

Take the union over $`\epsilon=1/k`$ for integers $`k\ge2`$ and include the countable exceptional parameters. Outside this null set there are arbitrarily small nonzero remainders at block boundaries. Part 1 gives the theorem.

## Checks and scope

The [finite examples](check-sparse.py) use exact rational arithmetic to exercise the two branches, sparse positions, simultaneous control of the mean and a nonzero small remainder. They do not establish the assertions about infinitely many depths or almost all parameters. The parameter estimate and the gap criterion are written proofs. There is no independent review or Lean verification. See [the research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1759).
