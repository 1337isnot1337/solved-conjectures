# A movement obstruction for the cubic block comparison

Research note by OpenAI Codex and Cinna Davis, 27 December 2026. Independent review pending.

The subgroup problem (<https://github.com/1337isnot1337/solved-conjectures/issues/351>) leads to a comparison of two permanents for blocks of size three. This note gives a necessary condition for a smallest counterexample to the stronger comparison with entrywise moduli. The three vectors in each block may have arbitrary correlations. The subgroup conjecture remains open here.

Let $`A`$ be the Gram matrix of $`n`$ triples of complex unit vectors, and let $`G`$ have entries $`G_{ij}`$ equal to the permanents of its three-by-three blocks. Write $`P_i=G_{ii}`$, $`g_{ij}=|G_{ij}|/\sqrt{P_iP_j}`$,
$`R=\mathop{\mathrm{per}} A/\prod_i P_i`$ and $`Z=\mathop{\mathrm{per}} g`$. A vanishing vector makes both unnormalized sides zero. Otherwise rescaling to unit length preserves the comparison. The stronger target $`R\ge Z`$ implies the signed comparison by the triangle inequality.

Draw a permutation $`\pi`$ with probability $`Z^{-1}\prod_i g_{i,\pi(i)}`$. Write $`w_{ij}=\Pr(\pi(i)=j)`$, $`p_i=1-w_{ii}`$ and $`x_{ij}=w_{ij}/p_i`$ for $`j\ne i`$ when $`p_i>0`$. Use $`H`$ for entropy in nats, including binary entropy on scalar inputs. Put

```math
 k(p)=\frac{2\log 2}{3}+\frac p{12},
 \qquad
 J_i=H(p_i)+p_i\left(\frac{H(x_i)}{2}+
 k(p_i)\left(1-\sum_{j\ne i}x_{ij}^2\right)\right).
```

At $`p_i=0`$ take $`J_i=0`$.

**Proposition.** For every list of triples,

```math
 \log(R/Z)\ge\sum_i J_i + \frac{3n}{2}\log(0.5588).
```

If $`R\lt Z`$ and $`n`$ is minimal among all strict failures, more than one sixtieth of the vertices have $`p_i\lt 2/5`$.

## Provenance and the sublist issue

The Gaussian change of measure, scalar radial bound, matching representation of cofactors and random row order estimate below come from Qian Peng and Peiwei Wu, Block order three (<https://github.com/zxcipo753/lieb-1966-marcus-1965-permanental-dominance-resolution/blob/27d8653d18ee0d3676b2149f5a321a8caf1596c9/sec_a3_cubic.tex>), building on T. Zhang (<https://arxiv.org/abs/2612.07595>). The erratum (<https://github.com/zxcipo753/lieb-1966-marcus-1965-permanental-dominance-resolution/commit/0e2eaf2b2a363208819671cbeea90fe209d25b98>) identifies a missing term in the estimate for a random sublist. Here each fixed list has its own maximizing covariance. This gives a direct entropy criterion and, with pair deletion, the stated count of vertices.

For example, repeat the orthonormal triple four times. All contacts equal one. Select exactly one triple uniformly. The mean log of its normalized squared product norm is zero. In the proposed random-sublist estimate, all four inclusion probabilities equal $`1/4`$, every flow entry can be $`1/16`$, and each exposure coefficient is at least one. The proposed right side is at least $`\frac32\log(4\cdot0.5588)>0`$. Even the two-site deletion tests hold here, since the two-site norm squared is $`8`$ and the joint fixation probability is $`1/12`$. This example concerns the estimate on arbitrary sublists. The full list satisfies the permanent inequality.

## Fixed-list covariance

For the vectors $`u_{i\ell}`$ let $`Q_i(z)`$ be the product of the three linear forms $`u_{i\ell}^*z`$ divided by $`\sqrt{P_i}`$. For the standard complex Gaussian $`z`$, monomial orthogonality gives $`\mathbb E|Q_i|^2=1`$ and $`R=\mathbb E\prod_i|Q_i|^2`$. Work on the span of the vectors. Fix $`\beta=3/2`$, $`c=0.5588`$. For any positive definite Hermitian $`S`$ set

```math
 s_i^3=\frac{6}{P_i}\prod_{\ell=1}^3(u_{i\ell}^*S u_{i\ell}).
```

The radial estimate of Peng and Wu gives

```math
 \log R\ge\beta\sum_i\big[1+\log(c s_i^2/\beta)\big]-\mathop{\mathrm{tr}} S^2. \qquad (1)
```

Here are the details of this input. Replace each linear square $`r`$ by $`B(r)`$, equal to $`e^{3r/4}/4`$ up to $`r=1/3`$ and $`3re^{1/4}/4`$ thereafter. For an exponential variable $`Y`$ of mean one, $`\mathbb E B(Y)=1`$ and $`r-B(r)`$ changes sign once from negative to positive. Conditional on the coordinates perpendicular to the chosen unit vector, the product of the other factors has nondecreasing circular means in its direction. Indeed each factor has subharmonic logarithm, since $`t\mapsto\log B(e^t)`$ is convex nondecreasing, and the product is subharmonic. Thus every replacement decreases the integral weakly.

Set $`Y_0(v)=v-1-\log v`$. Choose $`V\succeq I`$ spectrally so that $`Y_0(V)=S^2`$. The Gaussian of covariance $`V`$ costs $`\mathop{\mathrm{tr}} S^2`$ in relative entropy. For a unit vector $`u`$, concavity of $`\sqrt{Y_0}`$ on $`[1,\infty)`$ gives $`Y_0(u^*Vu)\ge (u^*Su)^2`$. This concavity follows by differentiation from $`2Y_0(v)\le(v-1)^2`$. Jensen's inequality after the change of measure now gives (1) using $`3\cdot0.6151/6^{2/3}\ge c`$ and the scalar inequality

```math
 j(v)=\mathbb E\log B(vY)\ge\tfrac12(1+\log(2\cdot0.6151\,Y_0(v))),\qquad v>1.
```

For the latter put $`t=1/(3v)`$. Integration by parts gives

```math
 j(v)=-\log 4+\tfrac34 v(1-e^{-t})+\int_t^\infty e^{-u}\,du/u .
```

Its derivative in $`\log Y_0(v)`$ equals $`\frac34[v-(v-1)e^{-t}]Y_0(v)/(v-1)`$. Both positive factors increase, by $`e^t-1>(v-1)/(3v^2)`$ and decrease of $`\log v/(v-1)`$. The derivative lies between $`0.499`$ and $`0.5`$ at $`3.99`$, and between $`0.5`$ and $`0.501`$ at $`4`$. The interval in $`\log Y_0`$ has length below $`0.005`$ and the slack at $`4`$ exceeds $`0.00003`$. This covers the minimum. The arithmetic check below uses the alternating series for the exponential integral at $`1/12`$.

To choose $`S`$, maximize $`\sum_{i,\ell}\log(u_{i\ell}^* S u_{i\ell})-\mathop{\mathrm{tr}} S^2`$ on the positive semidefinite cone. A maximum exists by decay at infinity, interpreting the log of zero as negative infinity. A singular maximizer with all arguments positive is impossible. Adding a small multiple of its kernel projection gains at first order somewhere because the vectors span, and the cost increases quadratically. At the interior maximum put

```math
 C_i=\frac{s_i}{3}\sum_{\ell=1}^3\frac{u_{i\ell}u_{i\ell}^*}{u_{i\ell}^*S u_{i\ell}} .
```

Stationarity and the definition of $`C_i`$ give

```math
 S=\beta\sum_i C_i/s_i,\qquad
 \mathop{\mathrm{tr}}(SC_i)=s_i,\qquad
 \mathop{\mathrm{tr}} S^2=\beta n .
```

For all $`i,j`$ one has $`\mathop{\mathrm{tr}}(C_i C_j)\ge g_{ij}^{2/3}`$. To see this, divide each vector $`u`$ in the two triples by $`\sqrt{u^*Su}`$ and take the cross Gram matrix $`D`$. The three-column permanent bound gives $`|\mathop{\mathrm{per}}D|^2\le(4/3)(\|D\|_F^2/3)^3`$. In fact normalize the three columns, ignoring a zero column which is immediate. For two unit columns $`v,w`$ the sum of squared two-row permanents is $`1+|v^*w|^2-2\sum_r|v_rw_r|^2\le4/3`$. Expand on the last column, apply Cauchy–Schwarz and restore the lengths by AM–GM. Substitution gives the trace comparison since $`\mathop{\mathrm{tr}}(C_i C_j)=s_i s_j\|D\|_F^2/9`$ and $`|\mathop{\mathrm{per}}D|^2=36g_{ij}^2/(s_i^3s_j^3)`$.

The matrix $`T_{ij}=\beta\mathop{\mathrm{tr}}(C_i C_j)/(s_i s_j)`$ is symmetric and stochastic. Nonnegativity of the row relative entropies against $`T`$ gives, for any doubly stochastic $`W`$ supported on positive contacts,

```math
 \log R\ge \beta n\log c+\beta\sum_i H(W_i)+\sum_{i,j}W_{ij}\log g_{ij}. \qquad (2)
```

Indeed (1) at the maximum is $`\beta\sum_i\log(c s_i^2/\beta)`$, and the two occurrences of $`\log s_i`$ in the relative entropy sum have unit weight by the two marginals. Use $`W=w`$. The Gibbs identity $`\log Z=H(\pi)+\sum w_{ij}\log g_{ij}`$ leaves the lower bound $`\beta n\log c+\beta\sum_i H(w_i)-H(\pi)`$.

## Entropy and pair deletion

Reveal the rows in independent uniform random order. When revealing a row use its marginal $`v`$ restricted to available columns and renormalized as the prediction. Expected log loss bounds conditional entropy above. Given the entire permutation and a row time $`1-s`$, the true column remains available, and the others remain available independently with probability $`s`$. Averaging the log normalizer over the true column gives

```math
 H(\pi)\le\sum_i[H(w_i)+T(w_i)],\qquad
 T(v)=\int_0^1\mathbb E\,\psi\left(\sum_j v_j E_j\right)\frac{ds}s,
 \quad \psi(u)=u\log u,
```

where the $`E_j`$ are independent Bernoulli variables of parameter $`s`$, and $`\psi(0)=0`$. Indeed conditioning on $`E_j=1`$ costs the factor $`1/s`$ in the expression for the prediction of column $`j`$.

Write $`v=(1-p,p x)`$ and $`Y=\sum_j x_j E_j`$, so $`\mathbb E Y(1-Y)=s(1-s)B`$ with $`B=1-\sum x_j^2`$. Replacing the integrand as a function of $`Y`$ by its chord between zero and one gives $`-H(p)/2`$ after integration, the two-column value. When the diagonal column is available the chord gap is at least $`p^2 Y(1-Y)/2`$ by $`\psi''\ge1`$ on the unit interval, contributing at least $`p^2 B/12`$. When unavailable the gap is $`pY(1-Y)\rho(Y)`$ with $`\rho(y)=-\log(y)/(1-y)`$, convex decreasing by its integral as the average reciprocal of $`y+(1-y)t`$ on $`0\le t\le1`$. The measure weighted by $`Y(1-Y)(1-s)/s`$ has mass $`B/3`$ and mean of $`Y`$ at most $`1/2`$ if nonzero. Expand $`Y(1-Y)`$ into $`x_jx_l E_j(1-E_l)`$ for distinct ordered pairs. Averaging both orders gives $`(x_j+x_l)/2+s(1-x_j-x_l)`$ at fixed $`s`$, and the induced density of $`s`$ is $`3(1-s)^2`$, with mean $`1/4`$. Jensen now gives a contribution at least $`2pB\log(2)/3`$. Thus

```math
 -T(v)\ge H(p)/2+p k(p)B .
```

Combining this with (2) proves the first assertion.

Assume a shortest failure. Squared Gaussian product norms are supermultiplicative across disjoint sublists. Indeed, if $`M_f`$ denotes multiplication by a homogeneous polynomial $`f`$, the product rule and the adjoint relation between multiplication by a coordinate and differentiation give

```math
 M_f^*M_f=\sum_\alpha M_{\partial^\alpha f}M_{\partial^\alpha f}^*/\alpha! .
```

The highest derivatives give $`\|f\|^2 I`$. Consequently no vertex is isolated, and if $`z`$ is the probability that $`i,j`$ are both fixed, then $`z R_{ij}\lt 1`$, where $`R_{ij}`$ is the normalized squared norm for those two triples. This follows by deleting the pair and applying minimality to the complement.

In fact $`R_{ij}\ge1+7g_{ij}^2`$. Write $`Q_i(z)=v_i^*z^{\otimes 3}/\sqrt6`$ for a symmetric unit tensor and flatten $`v_i`$ into a matrix $`F_i`$ with the first tensor slot as its row index. It has rank at most three, since this slot lies in the span of the three roots. Gaussian pairings give

```math
 R_{ij}=1+9\|F_i^*F_j\|_F^2+9\|F_jF_i^*\|_F^2+g_{ij}^2 .
```

Group the pairings by the number of slots exchanged in each direction. Exchanging $`k`$ slots contributes $`\binom3k^2`$ copies of the squared norm of the contraction on those slots, since there are $`6^2\binom3k^2`$ bijections and the tensors are symmetric. Both matrices in the middle terms have trace of modulus $`g_{ij}`$ and rank at most three. This proves the bound by Cauchy–Schwarz on the ranges.

Put $`h=w_{ij}=w_{ji}`$ by inversion symmetry. The transposition has probability $`z g_{ij}^2`$, so $`2h-z g_{ij}^2\le p_i`$. As $`g_{ij}\le1`$ and $`z(1+7g_{ij}^2)\lt1`$, one has $`z g_{ij}^2\lt 1/8`$. Therefore

```math
 x_{ij}\le \tfrac12+1/(16p_i). \qquad (3)
```

We also need $`x_{ij}\le\sqrt{(1-p_i)/p_i}`$. Here is the matching argument for this bound. Form a real vector indexed by a collection of disjoint oriented odd cycles of lengths at least three, and a set $`S`$ of remaining vertices. The coordinate is the sum of products of $`g`$ on perfect matchings of $`S`$, multiplied by the square root of the cycle weight divided by $`\sqrt Z`$. Its squared norm is one. Superposing two perfect matchings gives doubled edges and even cycles, with two colorings for each cycle of length at least four corresponding to its orientations. Vertices outside the cycles and $`S`$ are fixed.

On the coordinates where $`i`$ is outside the odd cycles, form $`U_i`$ by removing $`i`$ from the index set when present and $`V_i`$ by inserting it when absent. In each case discard other coordinates, including those with $`i`$ on a held-out odd cycle. The two resulting vectors have disjoint support, with squared norms $`e_i`$ (probability of lying on an even cycle) and $`1-p_i`$. For $`i\ne j`$,

```math
 \langle U_i,U_j+V_j\rangle=\langle V_i,U_j+V_j\rangle
     =w_{ij}/g_{ij}
```

on every positive edge. In each sum the two matching sets differ at $`i,j`$ alone. The unmatched ends form a path with prescribed initial color. Its length is even for two removals or two insertions, odd otherwise. Closing the path with the edge from $`i`$ to $`j`$ gives exactly the terms containing that arrow, with the closing weight omitted. The other components have the multiplicities from the norm calculation. Bessel's inequality and $`\|U_j+V_j\|^2\le1`$ now give $`(w_{ij}/g_{ij})^2\le e_i(1-p_i)/(e_i+1-p_i)\le p_i(1-p_i)`$. The desired second cap follows.

## Counting low-movement vertices

For $`p=p_i\ge2/5`$, the following table gives an upper bound $`u`$ on the largest entry of $`x_i`$. Use (3) for the first two rows and the second cap thereafter.

| Range of $`p`$ | $`u`$ |
| --- | --- |
| $`[0.4,0.7]`$ | $`21/32`$ |
| $`[0.7,0.8]`$ | $`3/5`$ |
| $`[0.8,0.86]`$ | $`1/2`$ |
| $`[0.86,0.9]`$ | $`41/100`$ |
| $`[0.9,1]`$ | $`1/3`$ |

For $`u\ge1/2`$ merging masses up to the cap gives $`H(x_i)\ge H(u)`$ and $`1-\sum_j x_{ij}^2\ge2u(1-u)`$. Equivalently, move mass from smaller to larger entries until at most one positive entry is below the cap. For $`u\lt 1/2`$ use $`H(x_i)\ge-\log u`$ and $`1-\sum_j x_{ij}^2\ge1-u`$. In each interval replace $`k(p)`$ by its value at the left endpoint. The resulting lower bound for $`J_i`$ is concave in $`p`$ and exceeds $`0.89`$ at both endpoints. Also $`-(3/2)\log c\lt 0.875`$. Since every $`J_i`$ is nonnegative and $`(59/60)\cdot 0.89>0.875`$, a failure requires more than $`n/60`$ vertices below $`2/5`$.

The arithmetic check (<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/lieb-permanental-dominance/check_cubic_field.py>) uses Python 3.11 or later with the standard library. Run the file without arguments to check the bounds for the radial estimate and the table using rational series. It does not check the analytic arguments. An argument for low-movement vertices and their interactions with the other vertices is still needed.
