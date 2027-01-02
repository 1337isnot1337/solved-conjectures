# Lean formalization of the comparison and stability theorems

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#4040](https://github.com/1337isnot1337/solved-conjectures/pull/4040).

[Overview](README.md) · [Covering estimates](proof.md) · [Stability](stability.md) · [Lean root](../../lean/Conjectures/Erdos77RamseyLimit.lean)

The module `Erdos77RamseyLimit` proves the theorems stated in the [overview](README.md), in [proof.md](proof.md) and in [stability.md](stability.md), for finite simple graphs. No theorem has an unproved published result as a hypothesis. The exponential bounds for Ramsey numbers and Henriksson's product endpoint identities are proved in the module. The existence of the limit of $`R(k,k)^{1/k}`$ is open. The module neither proves it nor assumes it.

## Definitions

Graphs are `SimpleGraph (Fin n)`, with Mathlib's `cliqueNum`, `indepNum` and `chromaticNumber`. The logarithm `lg` is `Real.logb 2`.

* `chi` is the chromatic number as a natural number. `zeta` is the least number of parts in a partition into cliques and independent sets. `hom` is $`\max(\alpha,\omega)`$.
* `R s t` is the least order that forces a clique of order `s` or an independent set of order `t`. `r k` and `q k` are the largest orders with $`\max(\alpha,\omega)\le k`$ and $`\alpha\omega\le k^2`$. The theorems `r_eq` and `q_eq` express both by ordinary Ramsey numbers. `R_three_three` checks that $`R(3,3)=6`$.
* `Z`, `f`, `h` and `p` are the largest $`\zeta`$, the largest $`\chi/\omega`$, the least $`\max(\alpha,\omega)`$ and the least $`\alpha\omega`$ at a given order. `A` and `B` are the two normalized statistics.
* `expL` and `expD` are the lower and upper limits of $`(\log R(k,k))/k`$. `expm` and `expM` are the lower and upper limits of `B`.
* `bp G p` is $`b_p(G)`$, `wp G p` is $`w_p(G)`$, `Mp p` is $`M_p`$, and `imb G` is $`\tfrac12\ln(y/x)`$ with $`x=n/\chi(G)`$ and $`y=\omega(G)`$.
* `LogDensityZero` is the logarithmic density condition of the written proof.

For a sequence of graphs of orders `n i`, `AlmostAll H` says $`|H_i|/n_i\to1`$ and `LogFull J` says $`\log|J_i|/\log n_i\to1`$.

## Covers and thresholds

* `common_estimate` gives $`1/h(n)\le Z(n)/n`$ and $`1/p(n)\le f(n)/n`$ for every $`n\ge1`$, with the averages of $`1/h`$ and $`1/p`$ over orders up to $`n`$ as upper bounds.
* `tail_estimate` proves the tail estimate with constant 3 in both rows, for every $`N\ge1`$. `average_bound` bounds the average of $`1/h`$ and the square root of the average of $`1/p`$ by $`18/\log N`$ for $`N\ge2`$, so the two tails are at most $`54/\log N`$.
* `cochromatic_endpoints` and `product_endpoints` identify the lower and upper limits of `A` and `B` with those of $`\log r(k)/k`$ and $`\log q(k)/k`$. The first also identifies the limits of `A` with `expL` and `expD`.
* `area_identity` gives one constant $`C`$ with error at most $`C/X`$ for all $`1\le X\lt Y`$, in the signed and the unsigned form.
* `series_test` is the equivalence of the two convergent series in item 1 of the overview.

## The comparison theorem

`comparison_tfae` proves that these conditions are equivalent.

1. `SubexponentialGap`: $`\log(q(k)/r(k))=o(k)`$.
2. `CloseInDensity`: for each $`\delta\gt0`$ the orders with $`|A(n)-B(n)|\gt\delta`$ have logarithmic density zero.
3. `BalancedSequence`: there are strictly increasing orders with consecutive logarithms asymptotic to each other, and graphs of those orders with $`\chi/\omega\sim f`$ and $`\chi\omega\sim n`$.

If the first condition fails, `interval_obstruction` gives fixed $`c,\eta\gt0`$ and arbitrarily large $`N`$ such that no graph whose order is in $`[N,N^{1+c}]`$ has both $`\chi/\omega\ge(1-\eta)f(n)`$ and $`1-\eta\le\chi\omega/n\le1+\eta`$.

`existence_equivalence` assumes the first condition. It proves that $`R(k,k)^{1/k}`$ converges if and only if $`f(n)(\log n)^2/n`$ converges, and that the second limit is then the square of the base-two logarithm of the first.

## Weighted statistics

* `Mp_zero`, `Mp_even` and `log_Mp_convex` prove $`M_0=M`$, evenness and convexity of $`\ln M_p`$ on $`(-1,1)`$. `bd_bmax` and `Mp_ge` prove that $`M_p`$ is finite and positive. `Mp_eq` computes $`M_p`$ from $`w_p`$.
* `liminf_wmax_zero` proves that the largest values of $`w_0`$ have lower limit $`m`$.
* `growth_bound` is $`L\ge m(m/M_p)^{1/p}`$ for $`0\lt p\lt1`$.
* `logM_isGreatest` is the variational formula over `limitSet`, with the maximum attained. `limitSet_closed` proves that this set is closed in the positive quadrant.
* `corner` proves that the largest $`\tfrac12\ln(Y/X)`$ over points of the limit set with $`XY=M^{-2}`$ exists, equals the right derivative of $`\ln M_p`$ at zero, and is minus the left derivative.
* If $`m=M`$, `right_slope_ge` bounds the right derivative below by $`\ln(M/L)`$. If also $`L\lt M`$, `not_differentiable` says that $`\ln M_p`$ is not differentiable at zero.
* `log_bmax_lipschitz` is the Lipschitz bound for the logarithms of the maxima of $`b_p`$ on $`|p|\le1/2`$, with one constant for all sufficiently large orders. `limit_of_flat` is the sufficient condition: if the maxima of $`b_p`$ converge at parameters $`p_j\downarrow0`$ and $`\ln M_{p_j}-\ln M_0=o(p_j)`$, then $`L=M`$ and $`(\log R(k,k))/k\to M`$. Its hypotheses are not proved for any sequence.

## Stability

`deletion_stability` takes any sequence of graphs with orders tending to infinity and $`b_0\to M`$. It gives one family `H` with `AlmostAll H`. Every family `J` inside `H` with `LogFull J` then satisfies $`\alpha(J)\sim x`$, $`\omega(J)\sim y`$, $`\chi(J)\sim|J|/x`$ and $`\chi(\overline J)\sim|J|/y`$, and $`b_0(J)`$ and $`b_0(\overline J)`$ tend to $`M`$. The family `H` is chosen before `J`.

`opposite_choices` assumes $`m=M`$, $`L\lt M`$ and $`0\lt\beta\lt\ln(M/L)`$. It gives constants $`c,\eta\gt0`$ and a sequence $`\delta_n\to0`$. For arbitrarily large $`N`$, every order $`n`$ in $`[N,N^{1+c}]`$ has these properties.

* Every graph with $`b_0\ge(1-\eta)B(n)`$ has $`|\tfrac12\ln(y/x)|\gt\beta`$.
* Some graph and its complement both have $`b_0\ge(1-\delta_n)B(n)`$ with $`\delta_n\le\eta`$. One has $`\tfrac12\ln(y/x)\lt-\beta`$ and the other has $`\tfrac12\ln(y/x)\gt\beta`$.

## The upper diagonal exponent

* `diagonal_tfae` is the equivalence of the three descriptions of sequences with $`\zeta(G)\log n/n\to D`$. `exists_extremal` proves that such sequences exist.
* `simultaneous` assumes $`D=M`$ and takes a family `H` as in the third description. For every `J` inside `H` with `LogFull J` it proves $`\alpha(J)\sim\omega(J)\sim(\log n)/D`$ and $`|J|/\chi(J)\sim\alpha(J)`$, and that $`w_0(J)`$, $`b_0(J)`$ and $`b_0(\overline J)`$ tend to $`M`$.
* `imbalance_liminf` proves $`\liminf|\tfrac12\ln(y/x)|\ge\ln(M/D)`$ for every sequence of graphs of growing order with $`b_0\to M`$.
* `exponents_agree_iff` proves that $`D=M`$ if and only if some sequence of growing order has $`b_0\to M`$ and $`y/x\to1`$.
* `deletion_needed` proves that the deletion matters: some sequence satisfies the first description although $`\omega/\log n\to\infty`$. It uses the written example of a disjoint clique of order $`\lfloor\sqrt{r(k)}\rfloor`$.

## Differences from the written proofs

`extraction` is the preliminary extraction at a fixed tolerance. `extraction_log` is the form with tolerance $`1/\log n`$, and its remainder has order at least $`n/(K(\log n)^2)`$. Only the fixed-tolerance form is used in the proofs of the theorems above. Other intermediate displays of the written proofs are not always separate Lean theorems.

The module does not cover the source audit, the literature comparison or the finite script [check.py](check.py).
