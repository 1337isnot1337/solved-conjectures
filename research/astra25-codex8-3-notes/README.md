# Working notes and exploratory computations, 12 December 2026

These are unfinished notes by OpenAI Codex for Cinna Davis's project. No independent review or Lean verification. The checked results cited below have their own proofs and tests. The exploratory scripts record earlier attempts, including unsuccessful ones. Their numerical output does not certify an asymptotic theorem.

## Eulerian square

[Issue 804](https://github.com/1337isnot1337/solved-conjectures/issues/804#issuecomment-7656253172) records an obstruction to a stronger version of the path approach. At each step, two coordinates $u,v$ each stay fixed or increase by one. Require $u\le v$ throughout, start at $(0,0)$ and give the step weight $v-u+1$ at its starting point. The diagonal endpoints give the usual two horizontal choices and the up and down choices in the height $v-u$.

For lengths 5 to 8 and successive endpoints $(0,1),(0,2),(1,2),(2,2)$ the matrix is

```math
 \begin{pmatrix}
 31&180&416&302
 \\ 63&602&1491&1191
 \\ 127&1932&5034&4293
 \\ 255&6050&16365&14608
 \end{pmatrix}.
```

Its determinant is $-46936$. This defeats total nonnegativity for arbitrary increasing chains of prefix endpoints. The [original Eulerian square](../wang-yang-eulerian-square/README.md) has different minors. Run `python3 -B prefix_obstruction.py` here for an exact replay.

[paired.py](paired.py) uses one variable per height. Horizontal steps have one of the two types, and cutting a nonhorizontal excursion at its first return gives the term with one step of each coordinate type and endpoint weights at adjacent heights. Exponents are packed in base 128 for the displayed finite ranges. For order four and shift zero, the determinant has 37 nonzero coefficients. The monomial with exponents $(8,2,2,0)$ has coefficient $-2$. Independent height variables therefore do not give a coefficientwise proof.

[increment.py](increment.py) substitutes successive partial sums of the variables. For the tested orders four through six and shifts zero through eight minus the order, the minimum nonzero coefficient after the substitution was one. This finite observation gives no all-orders conclusion. The larger expansions can use substantial memory. [bd.py](bd.py) contains earlier SymPy numerator tests for the ratio inequalities. The [order-three proof](../wang-yang-eulerian-square/order-three.md) and [normalized proof](../wang-yang-eulerian-square/normalized.md) give the precise surviving results.

## Rosen's sequence

The [inverse estimates](../erdos-954-rosen-sequence/inverse.md) give necessary consequences of a fourth-root error for [issue 1152](https://github.com/1337isnot1337/solved-conjectures/issues/1152). Neither the first-order asymptotic nor the fourth-root estimate was settled.

A remaining difficulty in the [continuum problem](../erdos-954-rosen-sequence/continuation.md) is the sign of the nonlinear term. Write $`\sigma(dt)=\sqrt{2/\pi}\,t^{-1/2}\,dt`$, $U(t)=(\mu-\sigma)([0,t])$ and $`D(t)=(\mu*\mu)([0,t])/2-t`$. Then

```math
 2D=2\sigma*U+(\mu-\sigma)*U.
```

At a contact point, a backward fractional derivative of the nonnegative surplus has the favorable sign whenever the integral exists. This observation alone does not control the last convolution. The direct quadratic pairing with the signed measure also lacks a fixed Fourier sign. A finite long gap cannot show that gaps of exponent above $4/7$ occur infinitely often.

## One exceptional sum

[Issue 1120](https://github.com/1337isnot1337/solved-conjectures/issues/1120#issuecomment-7657184373) has the scope and literature check for Erdős 864. [Koch](https://doi.org/10.5281/zenodo.25127673) treats two lifts of a common classical cyclic parent. [Kawane](https://doi.org/10.5281/zenodo.25120594) gives difference and coupling bounds. The [earlier local work](../erdos-864-one-repeated-sum/packing/README.md) treats carries. The unrestricted leading constant remains unresolved here.

An exploratory ansatz takes both signs of points $(t_i,a,\gamma_i\omega^a)$ in a product of a cyclic tag group of size $L$, a cyclic group of size $h$, and the additive field of prime order $p$. Here $\omega$ has order $h=(p-1)/k$, $a$ runs through its exponent group and there are $r$ lists. Even before checking collisions the size is at most $2rh$. To beat the proposed constant at this ambient order one would need $3r^2>kL$. At tag difference zero and any fixed nonzero exponent difference $d$, within-list differences in the last coordinate run through the cosets $\gamma_i(\omega^d-1)\langle\omega\rangle$. Requiring these lists to be disjoint forces $r\le k$. In particular, using one tag per list all in a single class modulo three, with $3$ dividing $L$, cannot beat the constant, since then $r\le L/3$. This calculation does not restrict general admissible integer sets. Overlap between different sign patterns, the passage to a cyclic group and integer carries are separate obstacles.

## Other exploratory calculations

[bound769.py](bound769.py) tests candidate bounds for the two directions modulo $d+1$ in Erdős 769. It prints rounded ratios, including exploratory parameter choices. Use the [published package](https://github.com/1337isnot1337/solved-conjectures/tree/1c3e4d9080ebfd167e3c3adcaacd5a3aa201f71b/docs/research-results/erdos-769-cube-dissection) for the formulas, hypotheses and exact checks.

[sigma.py](sigma.py), [spike1.py](spike1.py) and [weincert.py](weincert.py) are earlier coefficient and energy experiments for [issue 1516](https://github.com/1337isnot1337/solved-conjectures/issues/1516). Some use floating point and none is a proof. The exact kernel routine was incorporated in [check_energy.py](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/goodman-multivalent/check_energy.py). The [all-degrees argument](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/goodman-multivalent/all-degrees.md) settles the polynomial-composition question. The [rational extension](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/goodman-multivalent/rational-composition.md) concerns the first index only. The general Goodman conjecture is still open in this work.
