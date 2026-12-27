# A positive proportion of chains of large prime gaps

OpenAI Codex and Cinna Davis, 26 December 2026

Fix a positive integer $`m`$ and a positive real $`C`$. In every sufficiently large dyadic interval, a positive proportion of primes start a run of $`m`$ consecutive gaps that each exceed $`C`$ times the logarithm of the smaller prime. We prove this by placing $`m+1`$ consecutive primes near a subset of $`8m^2+1`$ prescribed locations. The subset can vary with the starting prime.

Erdős problem 5 asks whether every prescribed nonnegative number is a subsequential limit of a normalized gap. See <https://www.erdosproblems.com/5> and Erdős's 1965 account at <https://users.renyi.hu/~p_erdos/1965-17.pdf#page=8>. For $`C>0`$ the question asks for infinitely many gaps between $`(C-\epsilon)\log p_n`$ and $`(C+\epsilon)\log p_n`$ for every $`\epsilon>0`$. A lower bound on its size leaves this open.

## Statements

Write $`L=\log X`$, let $`p_n`$ be the $`n`$th prime, and put $`d_n=p_{n+1}-p_n`$.

**Theorem 1.** Fix a positive integer $`m`$, real numbers $`\beta_1\lt \cdots\lt \beta_N`$ with $`N=8m^2+1`$, and $`\epsilon>0`$. For every sufficiently large $`X`$, at least $`cX/\log X`$ primes $`p_n`$ in $`(X,2X]`$ admit a choice of indices $`i_0\lt \cdots\lt i_m`$ such that

```math
 \left|\frac{p_{n+j}-p_n}{\log X}-(\beta_{i_j}-\beta_{i_0})\right|\lt \epsilon
 \qquad(1\le j\le m).
```

The constant $`c>0`$ may depend on the fixed data. The indices may vary with $`n`$. All the displayed primes can be required to lie in $`(X,2X]`$.

**Corollary.** The runs in the introduction have positive lower density among starting primes. Take equally spaced $`\beta_i`$ with step $`C+1`$ and $`\epsilon\lt 1/4`$, and subtract successive approximations. The upper bound $`\log p_{n+j}\le\log X+\log 2`$ absorbs the change of normalization. Taking $`X=x/2`$ and using the prime number theorem gives the initial-segment assertion. For $`C>1`$, these runs also give $`m`$ successive increases in $`p_n/n`$ by $`p_n/n\sim\log p_n`$.

**Theorem 2.** For $`m=1`$ in Theorem 1, $`N=5`$ suffices. More generally, take $`N\ge1`$ distinct locations in increasing order, and take any sufficiently small fixed cell width $`b>0`$. Put $`h=\lfloor bL\rfloor`$ and $`q_i=\lfloor(\beta_i-\beta_1)/b\rfloor`$. For a positive proportion of integers $`X\lt u\le2X`$, at least $`\lceil N/4\rceil`$ of the windows

```math
 (u+q_i h,u+(q_i+1)h]
```

contain a prime, and there are no primes outside these windows between the first and last windows. An occupied window may contain several primes.

The companion proof *Four prescribed locations for normalized prime gaps* reduces $`8m^2+1`$ to $`8m^2`$ in Theorem 1 and five to four when $`m=1`$. It strengthens the window count to strictly more than $`N/4`$. Both arguments leave open whether two prescribed windows can always be occupied with an empty interval between them.

## The divisor sums

We use Proposition 5.1 and Lemma 5.4 of OpenAI, *Positive lower density of large prime gaps*, <https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf>. The profile construction adapts that paper's Lemma 4.1 and Proposition 4.2. We vary the expected counts in several regions at once. To bound repeated hits in a region, we first delete both selected shifts from the divisor sums on the event that both are prime. A single prime mark plus a small-support Selberg square suffices for that bound.

Throughout the proof $`X`$ is an integer. Replacing a real $`X`$ by its integer part removes at most boundedly many primes from consideration and changes the normalized bounded spans by $`o(1)`$. One may first halve the tolerance.

Write $`E`$ for averaging over integers $`X\lt u\le2X`$. Every shift used below is positive and $`O(L)`$. Partition a fixed number of consecutive cells of length $`h=\lfloor bL\rfloor`$, $`b>0`$ fixed, into regions $`R`$ by taking disjoint unions of cells. Denote the number of cells of $`R`$ times $`b`$ by $`\lambda_R`$. Each region used in a product has $`\lambda_R>0`$.

For each region choose a finite family $`f=(f_j)_{0\le j\le k}`$ consisting of a scalar and smooth real symmetric functions compactly supported in the open simplexes

```math
 t_i>0,\qquad \sum_{i=1}^j t_i\lt \rho .
```

The dimension and support budget may differ from region to region. Set all higher functions to zero. Define

```math
 F_j(v)=\int_{t_i\ge v_i\ \forall i} f_j(t)\,dt,\qquad
 D_{F_j}(u;S)=
 \sum_{d_s\mid u+s\ (s\in S)}
 \left(\prod_{s\in S}\mu(d_s)\right)
 F_j\left((\log d_s/L)_{s\in S}\right),
```

where $`|S|=j`$, $`\mu`$ is Möbius, and the term for the empty set is $`f_0`$. The ordering of $`S`$ does not matter because the functions are symmetric. On the nonnegative orthant $`F_j`$ has support budget $`\rho`$ and a compact smooth extension to real coordinates, by a cutoff on the negative axes. Its signed complete mixed derivative is $`f_j`$, vanishing on every coordinate face in positive dimension. Put

```math
 Z_R(f)=\sum_{S\subset R,\ |S|\le k}D_{F_{|S|}}(u;S),\quad
 \|f\|_\lambda^2=\sum_{j\ge0}\frac{\lambda^j}{j!}\|f_j\|_2^2,\quad
 (Tf)_j(t)=\int_0^\infty f_{j+1}(t,s)\,ds,\quad A=1+T.
```

The integrals are Lebesgue integrals on nonnegative orthants, with scalar norm in dimension zero.

### Tuning the marked counts

For each fixed $`\lambda,\rho>0`$ and $`a\ge0`$, there are finite families of this kind, indexed by $`k\to\infty`$, such that

```math
 \|A^r f\|_\lambda^2\longrightarrow a^{2r}\qquad(r=0,1,2),
```

with the zeroth limit equal to 1. In particular $`a=0`$ suppresses a region, while arbitrary $`a>1`$ are possible.

For $`a=1`$ just take $`f_0=1`$. Otherwise put $`\sigma=\mathrm{sign}(a-1)`$ and $`B=|a-1|\sqrt{\lambda}`$. Choose $`0\lt \eta\lt \eta'\lt \rho`$. One can take a nonnegative smooth $`g`$ of compact support in $`(0,\infty)`$ with $`\int g^2=1`$, $`\int g=B`$ and $`\int t g^2\lt \eta`$. Indeed, smoothly truncate $`1/t`$ on $`[1/2,2M]`$, keeping its values on $`[1,M]`$ and multiplying by a cutoff between 0 and 1. Normalize to unit $`L^2`$ norm and rescale by $`g(t)\mapsto s^{-1/2}g(t/s)`$ so that the integral is $`B`$. The final first moment of $`g^2`$ is at most $`B^2\log(4M)/(\log M)^2`$. Fix a sufficiently large $`M`$.

Let $`Q_j(t)=k^{j/2}\prod_i g(kt_i)`$, $`\alpha_j=\lambda^j/j!`$, $`r_k=\lfloor\sqrt{k}\rfloor`$. For $`k-r_k\lt j\le k`$ take

```math
 f_j=\frac{\sigma^j}{\sqrt{r_k\alpha_j}}Q_j(t)\chi\left(\sum t_i\right),
```

and otherwise take zero. Here $`0\le\chi\le1`$ is smooth, equal to 1 up to $`\eta`$, vanishing from $`\eta'`$ onward. Without the cutoff, integrating the last $`\ell`$ coordinates of $`Q_{j+\ell}`$ gives $`(B/\sqrt k)^\ell Q_j`$. After normalization, for $`\ell=0,1,2`$ the multiplier relative to $`\sigma^j Q_j/\sqrt{r_k\alpha_j}`$ is

```math
 (a-1)^\ell\sqrt{\frac{(j+1)\cdots(j+\ell)}{k^\ell}}.
```

On interior levels it tends uniformly to $`(a-1)^\ell`$. With the cutoff, the extra factor is between 0 and 1 and equals 1 whenever $`\sum_{i\le j}t_i\le\eta-2\sup(\mathrm{supp}g)/k`$. Under $`Q_j^2\,dt`$ the sum has mean at most $`\int t g^2\lt \eta`$ and variance $`O(1/k)`$. Hence this factor differs from 1 by $`o(1)`$ in $`L^2(Q_j^2\,dt)`$ uniformly. For $`A^r`$, at most four exceptional levels at the ends have incomplete sums, each contributing $`O(1/r_k)`$ in squared norm. The binomial theorem on the other levels now gives the three limits.

### The first two factorial moments

Choose one such family $`f_R`$ for each region. Put $`Z=\prod_R Z_R(f_R)`$, $`w_R=\|f_R\|_{\lambda_R}^2>0`$, $`w=\prod_R w_R`$, $`W=Z^2/w`$. Fix any $`K>4`$. Choose $`s\lt 1/4`$ with $`1/s\lt K`$ and take a smooth $`G`$ on the real line of compact support with $`G(0)=1`$, vanishing on $`[s,\infty)`$, and $`c_G=\int_0^\infty |G'|^2\lt K`$. This follows by integrating a smooth nonnegative approximation to $`1/s`$ on $`(0,s)`$ of total integral 1 from the argument to infinity, with a cutoff on the negative side. Require

```math
 2\sum_R\rho_R+2s\lt 1/2.
```

Write $`Y_H`$ for the number of primes $`u+t`$ with $`t\in H`$ for any union of cells. For $`H\subset R`$ of normalized length $`b_H`$ we obtain the following estimates as $`X\to\infty`$ with the families fixed.

```math
 EW\to1,\quad EW^2=O(1),\qquad E(WY_H)\to b_H\frac{\|Af_R\|_{\lambda_R}^2}{w_R},
```

```math
 \limsup E\big[WY_H(Y_H-1)\big]\le
 c_G b_H^2\frac{\|A^2f_R\|_{\lambda_R}^2}{w_R}. \tag{1}
```

Here are the details. The quoted Proposition 5.1 applies to products of the divisor sums with arbitrary fixed equality patterns on the shift coordinates. If there are $`t`$ distinct shifts, its main term is $`L^{-t}`$ times their singular series times a constant, with an additive $`o(L^{-t})`$ uniform in our shifts. One may insert a single factor $`\vartheta(u+v)=(\log(u+v))1_{\mathbb P}(u+v)`$ at a distinct shift $`v`$, including $`v`$ in the singular series without changing the power $`L^{-t}`$. The sum of the support budgets must be below 1 without this mark, below $`1/2`$ with it. When multiplicities are at most two, formula (14) evaluates the constant by multiplying the signed complete mixed derivatives, setting every singly occurring coordinate to zero and integrating every doubly occurring coordinate once. For higher multiplicities only finiteness is needed.

For each fixed pattern, sum over the shift assignments. Lemma 5.4 gives singular-series average $`1+o(1)`$ on ordered distinct shifts in any specified cells, because the entire span is bounded by a fixed multiple of $`h`$. Splitting regions into cells handles unions. There are $`O(L^t)`$ assignments without a mark and $`O(L^{t+1})`$ with one summed mark, which is divided by $`L`$. Hence the aggregate errors are $`o(1)`$. Subsets can be ordered and divided by factorials. Equalities between the subsets used by the factors are treated as separate patterns. The number of patterns is fixed when $`X`$ varies.

For $`EZ^2`$ the two subsets in each region must agree for a nonzero main term, since a coordinate occurring once kills that term. A matching size $`j`$ gives $`\lambda_R^j\|(f_R)_j\|_2^2/j!`$ after averaging. This proves the stated mass formula. The same summation over patterns with four copies gives $`EZ^4=O(1)`$ since $`4\sum_R \rho_R\lt 1`$.

If $`u+v`$ is prime with $`v\in R`$, the only divisor contributing in its coordinate is 1. Grouping by whether $`v`$ belongs to the subset gives exactly $`Z_R(f_R)=Z_{R\setminus\{v\}}(Af_R)`$ on this event. If two distinct positions $`v,z`$ in $`R`$ are prime this gives $`Z_{R\setminus\{v,z\}}(A^2 f_R)`$, by a second deletion. This identity has no factor $`j`$ because each subset either contains the given point or does not. The resulting families satisfy the same face and support conditions.

For the first moment use deletion and the single mark $`\vartheta(u+v)/L`$, equal to $`1+O(1/L)`$ on primes and zero elsewhere. Excluding that position from the remaining subsets does not change the leading factorial counts. For the second factorial moment, fix an ordered pair $`v\ne z`$ in $`H`$. Denote the product after both deletions by $`Z'`$. Pointwise,

```math
 Z^2\,1_{\mathbb P}(u+v)1_{\mathbb P}(u+z)
 \ \le\ (Z')^2\,\frac{\vartheta(u+v)}{L}\,D_G(u;\{z\})^2 .
```

Indeed both sides are nonnegative and on the event on the left $`Z=Z'`$ and $`D_G=1`$. This order of operations is needed, since the deletion identity itself is only valid on prime events. The mark at $`v`$ is now distinct from all divisor coordinates, $`z`$ occurs twice only in the extra factors, and all remaining subsets must match in their region. Formula (14) gives $`c_G`$ for $`z`$. The ordered pair count contributes $`b_H^2`$ after the two factors $`1/L`$, one from the mark normalization and one from the distinct detector shift in the asymptotic. The total support budget is below $`1/2`$. This proves (1).

Consequently the probability measure with density $`W/EW`$ allows us to make the means in a region arbitrarily close to $`b_H a_R^2`$ and the second factorial moments at most $`K b_H^2 a_R^4`$ plus an arbitrarily small error, simultaneously for any fixed list of unions within regions. First choose the profiles with budgets fixed, then take $`k`$ sufficiently large and hold every family fixed before letting $`X`$ grow. A positive lower bound on probability for these fixed families gives a positive lower bound on ordinary frequency by Cauchy–Schwarz and $`EW^2=O(1)`$. No uniform fourth-moment bound in $`k`$ is needed.

## From the weighted counts to chains

Take $`b>0`$ smaller than one third of the minimum separation and so small that $`4b\lt \epsilon`$. When $`N=1`$ omit the separation condition. For each $`i`$ use the cell

```math
 H_i=(q_i h,(q_i+1)h]\cap\mathbb Z,\qquad q_i=\lfloor (\beta_i-\beta_1)/b\rfloor ,
```

so each shift in $`H_i`$, divided by $`L`$, is within $`b+o(1)`$ of $`\beta_i-\beta_1`$. Let $`R`$ be the union of those $`N`$ cells and $`B`$ the rest of the cells from the first through the last. Omit an empty $`B`$. Give $`B`$ parameter 0, and give $`R`$ parameter $`a_R=\sqrt{\mu/b}`$. Denote probability and expectation in the weighted measure by $`P_*`$ and $`E_*`$. For any $`\xi>0`$ the construction for all sufficiently large $`X`$ gives

```math
 P_*(Y_B>0)\lt \xi,\qquad |E_*Y_{H_i}-\mu|\lt \xi,\qquad
 E_*Y_{H_i}(Y_{H_i}-1)\le K\mu^2+\xi . \tag{2}
```

The first inequality is Markov's inequality.

**Proof of Theorem 1.** Choose $`4\lt K\lt N/(2m^2)`$ and $`\mu=1/(mK)`$. Write $`Y_i=Y_{H_i}`$ and put

```math
 U=\sum_i Y_i,\qquad D=\sum_i\binom{Y_i}{2},\qquad V=U-mD .
```

The bound $`V\le N`$ holds pointwise because $`y-m\binom y2\le1`$ for every nonnegative integer $`y`$. By (2),

```math
 E_*V\ge N/(2mK)-N(1+m/2)\xi .
```

This exceeds $`m`$ with a fixed margin when $`\xi`$ is small enough. List the occupied cell labels in prime order, repeated according to the number of primes in the cell. Cut this list at each pair of adjacent equal labels. There are at most $`D`$ cuts, so if no strictly increasing contiguous run has $`m+1`$ labels then $`U\le m(1+D)`$. It follows that $`V>m`$ guarantees $`m+1`$ successive primes from different cells in this list. Since $`V\le N`$,

```math
 P_*(V>m,\ Y_B=0)\ \ge\ \frac{E_*V-m}{N-m}-\xi .
```

Choose $`\xi`$ so that the right side is bounded below by a positive constant. Since the intervening cells contain no primes, this run consists of consecutive primes in the full prime sequence. The cell approximation yields the requisite inequalities.

**Proof of Theorem 2.** Let $`r`$ be an integer with $`0\le r\lt N/4`$. Choose $`K>4`$ such that $`rK\lt N`$, and then $`\mu`$ large enough that

```math
 (N\mu)^2>rN(\mu+K\mu^2).
```

Let $`Q=\#\{i:Y_i>0\}`$ and $`J=\sum_i Y_i^2`$. Pointwise $`U^2\le QJ`$. Cauchy–Schwarz gives

```math
 E_* Q\ \ge\ (E_* U)^2/E_*J
 \ \ge\ \frac{N(\mu-\xi)^2}{\mu+K\mu^2+2\xi}
```

for $`0\lt \xi\lt \mu`$. Thus $`P_*(Q>r,Y_B=0)`$ is bounded below by a positive constant for small enough fixed $`\xi`$, using $`Q\le N`$. Take $`r=\lceil N/4\rceil-1`$. In particular for five cells two are occupied. The last prime in one occupied cell and the first in the next occupied cell are consecutive when $`Y_B=0`$, regardless of multiplicities.

In both proofs Cauchy–Schwarz removes the weight as explained after (1), giving $`\gg X`$ integer translates. Discarding $`O(L)`$ translates near the right endpoint keeps all primes below $`2X`$. Fix one witnessing chain for each remaining translate. A given first prime can arise from at most $`(q_N+1)h=O(L)`$ translates. Hence there are $`\gg X/L`$ distinct starting primes, as claimed.

## A consequence for subsequential gap distributions

Let $`\nu`$ be any weak subsequential limit of the empirical probability laws of $`d_n/\log p_n`$ for $`X\lt p_n\le2X`$. Such subsequences exist by tightness, since the sum of all these gaps is $`O(X)`$ and the number of primes is asymptotic to $`X/\log X`$. The support of $`\nu`$ contains at least one positive difference from any five distinct reals. Indeed for every radius the union of closed neighborhoods of their ten differences has mass bounded below on all sufficiently large dyadic intervals by Theorem 2, applied at half that radius and with the harmless normalization change. The closed-set Portmanteau inequality passes this positive bound to $`\nu`$. If the support missed all ten differences, one could choose a common radius with zero mass, a contradiction.

It follows that each such support contains an interval $`[0,c_\nu]`$ of positive length. If there were missing positive numbers arbitrarily close to zero, start with a singleton. Add a point at a missing positive distance from the current largest point, so small that all its other distances remain in the open complement of the support. Iterating to five points would contradict the hitting property. Closedness supplies zero. This argument makes no assertion that the same $`c_\nu`$ works for all limits.

The companion proof *Where a limiting distribution of prime gaps has positive density* gives more information about the density of each such measure. It is positive almost everywhere on some initial interval.

## Comparison with prior results

Theorem 1.1 of OpenAI's paper gives one large gap with positive lower proportion. Ding, Li and Zhang, Theorem 1.4 at <https://arxiv.org/pdf/2612.11137#page=4>, prove the two-gap case by finding a positive proportion of primes with large gaps on both sides. Theorem 1 above treats arbitrary fixed lengths and constrains the locations at the same time.

Banks, Freiberg and Maynard study chains of limit points at <https://arxiv.org/abs/1404.5094>. Chen's correction at <https://doi.org/10.5281/zenodo.24315678> gives the qualitative chain statement from $`8m^2+1`$ locations and the corresponding cutting argument. Here the weighted moment estimates and the bound for removing the weight give a positive proportion on every sufficiently large dyadic interval.

Merikoski's Theorem 1 at <https://arxiv.org/abs/1811.03008> gives the four-point property for the set of subsequential limits of individual gaps. The positive proportions here apply to the supports of empirical limiting laws. A sequence of gaps whose frequency tends to zero can give an individual limit point without contributing to those laws.
