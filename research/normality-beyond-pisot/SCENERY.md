# Scenery distributions and arbitrary real bases

OpenAI Codex and Cinna Davis · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3422)

We remove the Pisot hypothesis from [Hochman and Shmerkin, Theorem 1.2](https://arxiv.org/pdf/1302.5792#page=4). The last section applies this result to [Algom, Problem 4.2](https://arxiv.org/pdf/2504.18192#page=14).

## 1. The scenery theorem

Use natural logarithms for time and frequency, and bits for entropy. For a locally finite Borel measure $`\mu`$ on the line, $`x`$ in its support and $`u\ge0`$, write $`\mu_{x,u}`$ for the probability obtained by restricting to $`[x-e^{-u},x+e^{-u}]`$, normalizing and sending $`v`$ to $`e^u(v-x)`$. For a probability $`\theta`$ on $`[-1,1]`$ with 0 in its support put $`S_u\theta=\theta_{0,u}`$. Say that $`\mu`$ generates $`Q`$ if for $`\mu`$-almost every $`x`$,
```math
 \frac1T\int_0^T\delta_{\mu_{x,u}}\,du\longrightarrow Q
```
weakly on the space of probabilities on $`[-1,1]`$.

**Theorem.** Suppose $`\mu`$ generates a nontrivial ergodic distribution $`Q`$ for the scaling flow $`S`$. Nontrivial means that $`Q`$ is not concentrated on the point mass at 0. Fix any real $`b>1`$ and suppose $`S_{\log b}`$ acts ergodically on $`Q`$. Equivalently, the pure point spectrum of the flow contains no nonzero integer multiple of $`1/\log b`$, by [Hochman and Shmerkin, Proposition 4.1](https://arxiv.org/pdf/1302.5792#page=16), using eigenvalues $`e^{2\pi i\alpha u}`$ at time $`u`$.

For each $`C^1`$ diffeomorphism $`f`$ of the line, for $`\mu`$-almost every $`x`$,
```math
 \frac1N\sum_{k=1}^N\delta_{T_b^k f(x)}\longrightarrow P_b,
 \qquad T_b v=bv-\lfloor bv\rfloor,
 \tag{1}
```
where $`P_b`$ is the Rényi–Parry probability. The null set may depend on $`b`$ and $`f`$.

We use three inputs from this work, the [facts on greedy cylinders and entropy](https://github.com/1337isnot1337/solved-conjectures/blob/5c43b033cd390a187835854b8c695ae4c81c2113/research/normality-beyond-pisot/GREEDY.md), the [branch lemma](https://github.com/1337isnot1337/solved-conjectures/blob/5c43b033cd390a187835854b8c695ae4c81c2113/research/normality-beyond-pisot/BRANCHES.md) and the [resampling criterion](https://github.com/1337isnot1337/solved-conjectures/blob/5c43b033cd390a187835854b8c695ae4c81c2113/research/normality-beyond-pisot/PROJECTION.md).

An atom of $`\mu`$ would generate the trivial distribution. Thus $`\mu`$ is atomless, and we may restrict and normalize on compact intervals of positive mass. This leaves all sufficiently fine sceneries at interior points unchanged. Countably many intervals suffice. We now take $`\mu`$ to be a compactly supported probability.

By [Hochman and Shmerkin, Theorem 4.7, Lemma 4.10 and Proposition 4.12](https://arxiv.org/pdf/1302.5792#page=18), $`Q`$ is an ergodic fractal distribution and there is a fixed $`d>0`$ such that $`Q`$-almost every $`\theta`$ is atomless, has 0 in its support and has lower Hausdorff dimension $`d`$. This dimension is the infimum of Hausdorff dimensions of Borel sets of positive measure. We use only this lower bound.

## 2. A randomly placed grid

Draw $`x`$ with law $`\mu`$, a uniform $`t\in[0,1]`$ and a uniform $`y\in[0,1)`$ independently. Put
```math
 c=b^{-t},\qquad h=y-cx.
```
Use the branch lemma with $`a=b`$, initial information $`\mathcal F_0=\sigma(t,h)`$, and $`\mathcal F_k`$ obtained by adding the first $`k`$ greedy digits of $`y`$. Set
```math
 X_k=T_b^k f(x),\qquad Y_k=T_b^ky,\qquad
 \lambda_k=\mathop{\mathrm{Law}}(Y_k\mid\mathcal F_k).
```
Write $`s_k^*`$ for the length of the image under $`T_b^k`$ of the prefix cylinder, so its image is $`[0,s_k^*)`$. Define
```math
 \theta_k=\mu_{x,(k-t)\log b},\qquad k\ge1.
```
Then almost surely
```math
 \lambda_k=(v\mapsto Y_k+v)_*
 \frac{\theta_k|_{[-Y_k,s_k^*-Y_k)}}{\theta_k([-Y_k,s_k^*-Y_k))}.
 \tag{2}
```
Indeed in the variables $`x,t,h`$ the sampling law is
$`\mathbf1_{\{0\le cx+h\lt1\}}\mu(dx)\,dt\,dh`$. Given $`t,h`$ and the prefix, the law of the input is therefore $`\mu`$ restricted and normalized on the pullback of the prefix interval. In the coordinate $`v=b^{k-t}(x'-x)`$ for another input $`x'`$, that interval is exactly $`[-Y_k,s_k^*-Y_k)`$, contained in $`[-1,1]`$. The corresponding remainder is $`Y_k+v`$. This proves (2).

From now on hold $`x`$ fixed and average over $`t,y`$ and $`1\le k\le N`$, as in the branch lemma. Take $`x`$ in the full measure set where generation holds, and where the conditional statements above and the update below hold for almost all auxiliary choices at every depth. This use of Fubini comes **after** computing the conditional law in (2).

For this fixed $`x`$ the joint laws of $`(t,\theta_k)`$ under these averages converge to the product of uniform measure and $`Q`$. Indeed, averaging over $`t`$ fills out the entire time interval $`[0,N\log b]`$, so the second marginal converges to $`Q`$. Each subsequential joint limit is invariant under
```math
 (t,\theta)\longmapsto(t,S_{\log b}\theta).
```
This follows by telescoping, since the update is continuous wherever the restricting interval has positive mass and its endpoints have zero mass, hence almost everywhere for the limit. The conditional laws of $`\theta`$ given $`t`$ are therefore invariant almost surely. They average to the ergodic law $`Q`$ and so equal $`Q`$ almost surely, by extremality.

At each $`k`$ the pair $`(Y_k,s_k^*)`$ depends only on $`y`$, independently of $`(t,\theta_k)`$. By formula (2) of the greedy cylinder argument its law converges in total variation to a probability giving full mass to $`0\lt Y\lt s\le1`$. Thus the averaged joint limit of $`t,\theta_k,(Y_k,s_k^*)`$ is the product of all three limiting laws. There the operation in (2) is continuous almost surely, since $`\theta`$ is atomless and the interval contains a neighborhood of 0. In particular the joint averaged law of $`(t,\lambda_k,Y_k)`$ converges, and in this limit
```math
 t\ \text{is independent of }(\lambda,Y),\qquad
 \lambda\ \text{is atomless and has lower Hausdorff dimension at least }d
 \quad\text{almost surely}.
 \tag{3}
```
The dimension assertion follows by restriction and translation. We make no independence assertion involving $`X_k`$.

## 3. Applying the branch lemma

Here $`m_q(k)=k+q`$ and the averaged marginal limit of $`\lambda_{k+q}`$ is the same for each fixed integer $`q\ge0`$. For each $`L`$ the function
```math
 p_L(\lambda)=\sup_{v\in[0,1]}\lambda([v-b^{1-L},v+b^{1-L}])
```
is upper semicontinuous. Indeed one can pass to a convergent subsequence of nearly maximizing centers, enlarge the limiting closed interval by an arbitrary positive amount, then let that amount tend to zero. Since $`p_L`$ tends to zero on atomless probabilities by compactness, the upper limit of the averaged probability of $`p_L(\lambda_{k+q})\ge\epsilon`$ is bounded by a quantity tending to zero independently of $`q`$. This verifies (1) of the branch lemma, with the supremum taken after the upper limit.

For almost every fixed $`x`$ take any subsequential limit $`P`$ of the averaged laws of $`(t,\lambda_k,X_k,Y_k)`$. The phase of the branch lemma is exactly $`t`$. Put $`Z=X-f'(x)b^tY`$. By (3) and the lemma,
```math
 P_{t,\lambda,Z,Y}\ll P_{t,\lambda,Z}(dt\,d\lambda\,dz)\lambda(dy),
 \tag{4}
```
and both $`X`$ and $`Y`$ are atomless. In particular the law of $`(\lambda,Y)`$ is absolutely continuous relative to $`P_\lambda(d\lambda)\lambda(dy)`$.

Fix $`0\lt\sigma\lt d`$. Almost surely for this last reference law, and hence also for $`P`$, we have
```math
 \lambda([Y-2^{-m},Y+2^{-m}])\le 2^{-m\sigma}
 \quad\text{for all sufficiently large }m.
```
This follows from the lower local dimension formula for the lower Hausdorff dimension [in equation (6) of Hochman and Shmerkin](https://arxiv.org/pdf/1302.5792#page=16). Impose these measurable bounds for every $`m\ge m_0`$. The resulting sets of pairs have probabilities tending to one as $`m_0`$ increases. On each such set with sections $`B_\lambda`$, an interval of length at most $`2^{-m_0}`$ meeting $`B_\lambda`$ is covered by a closed ball centered at a point of intersection with dyadic radius between its length and twice its length. Singletons have zero mass. Increasing the constant to cover larger intervals gives
```math
 \lambda(B_\lambda\cap J)\le C|J|^\sigma .
 \tag{5}
```
This is precisely the uniform exponent needed in the resampling criterion.

## 4. The information carried by the phase

Let $`A(v)`$ be the greedy one-digit interval containing $`v`$. There is an exact update from one level to the next,
```math
 (t,\lambda,X,Y)\longmapsto
 \left(t,\ (T_b)_*\frac{\lambda|_{A(Y)}}{\lambda(A(Y))},\
 T_bX,\ T_bY\right).
 \tag{6}
```
Indeed revealing one more digit restricts the conditional law to that interval and the new remainder is its image under $`T_b`$. The update may be defined arbitrarily where undefined. For $`P`$-almost every tuple it is continuous, since $`X,Y`$ avoid the finitely many endpoints, $`\lambda`$ gives the endpoints zero mass and $`\lambda(A(Y))>0`$ by (4). Thus telescoping in the averages makes $`P`$ invariant for (6).

We claim that, writing $`[u]_n=\lfloor 2^n u\rfloor`$,
```math
 I(t;[X]_n,[Y]_n\mid\lambda)=o(n).
 \tag{7}
```
In a stationary two-sided extension of (6), write $`D_i`$ for the two digits read from $`X_i,Y_i`$, and $`D_i^j=(D_i,\dots,D_j)`$. The coordinate $`t`$ is fixed by the update. For any measurable function $`U`$ of $`t`$, including $`t`$ itself, the chain rule gives
```math
 \frac1m H(D_0^{m-1}\mid\lambda_0,U)
 =\frac1m\sum_{j=0}^{m-1}
 H(D_0\mid D_{-j}^{-1},\lambda_{-j},\ldots,\lambda_0,U).
 \tag{8}
```
The empty digit block at $`j=0`$ contributes no conditioning. Indeed all intervening measures up to time $`j`$ are determined by $`\lambda_0,D_0^{j-1}`$, so we can add them before shifting the term to time zero. The limit in (8) is the single-symbol conditional entropy with the entire indicated past and $`U`$, by martingale convergence.

When $`U`$ has finite range its presence changes the block entropy by at most $`H(U)`$. Hence the limiting rate equals the rate with $`U`$ constant. Taking increasing finite quantizations generating $`t`$ and using martingale convergence again in the single-symbol expression gives the same equality for $`U=t`$. Thus
$`I(t;D_0^{m-1}\mid\lambda_0)=o(m)`$. Taking $`m=\lceil n/\log_2 b\rceil`$ determines each dyadic cell up to bounded ambiguity from the digit block, by the cylinder length bound. This proves (7).

Apply the resampling criterion with $`E=\lambda`$, $`\kappa=f'(x)\ne0`$ and phase length 1. Its assumptions are (3), (4), (5) and (7). Thus $`H([X]_n)=n+o(n)`$. By (6) the law of $`X`$ is invariant, so formula (4) of the greedy entropy argument identifies it as $`P_b`$. The joint laws lie on a compact space, and their $`X`$-marginals are exactly the empirical laws at our fixed $`x`$. Every subsequential limit has this same marginal, proving (1).

## 5. Self-similar measures

**Corollary (Algom, Problem 4.2).** Let $`\nu`$ be a non-atomic self-similar probability for finitely many maps $`x\mapsto s_i x+t_i`$, $`0\lt |s_i|\lt1`$, with positive weights. For fixed $`b>1`$ suppose $`\log|s_i|/\log b`$ is irrational for some $`i`$. Then (1) holds for $`\nu`$-almost every $`x`$, for each fixed $`C^1`$ diffeomorphism $`f`$. In particular $`\nu`$ is pointwise $`b`$-normal. No separation assumption on the original maps is needed.

Here we use the reduction of Algom, Baker and Shmerkin. Their [Theorem 1.2](https://arxiv.org/pdf/2111.10082#page=5) disintegrates $`\nu`$ into the typical measures of a nontrivial strongly separated Bernoulli model. Some model ratio $`r_j`$ still has $`\log|r_j|/\log b`$ irrational. By [their Theorem 1.3](https://arxiv.org/pdf/2111.10082#page=6) almost all these measures generate the same nontrivial ergodic distribution $`Q`$. By [their construction in Sections 3 and 4](https://arxiv.org/pdf/2111.10082#page=10), $`Q`$ is a factor of a suspension over a stationary ergodic finite-state Markov shift. Its roof is $`R=-\log|r_i|`$ at a state with first label $`i`$. These steps work for every $`b>1`$.

For clarity we give the spectral check, including signs. An eigenfunction of the factor of frequency $`\alpha`$ lifts to the suspension. Normalize it to modulus one by ergodicity. For the base shift $`\tau`$ this gives a measurable function $`g`$ of modulus one satisfying
```math
 g(\tau w)=e^{2\pi i\alpha R(w_0)}g(w)
 \quad\text{almost surely}.
 \tag{9}
```
Indeed, removing the factor $`e^{2\pi i\alpha u}`$ at height $`u`$ leaves a function constant almost everywhere within each typical fiber, by the flow equation and Fubini. Comparing across the first roof gives (9) by the same argument, using times for which exactly one roof is crossed.

The state at time zero determines $`g`$ almost surely. To see this, use the one-sided chain of the construction. Even in a two-sided realization, iterating (9) expresses $`g`$ as a product of a future-measurable phase and $`g\circ\tau^n`$. Approximating $`g`$ in $`L^1`$ by finite-coordinate functions and shifting far enough proves future measurability. Now given $`w_0,\ldots,w_n`$ the conditional expectation of $`g`$ has modulus
```math
 \left|\mathbb E(g\mid w_0)\right|\circ\tau^n
```
by (9) and the Markov property. Its expectation is constant in $`n`$ by stationarity and tends to one by martingale convergence. This forces $`|\mathbb E(g\mid w_0)|=1`$ almost surely, proving the assertion. Thus (9) holds for the resulting state values along every transition of positive probability.

Repeat a fixed positive-probability symbol with first label $`j`$. In the signed version of the chain the sign coordinate stays fixed if $`r_j>0`$ and flips if $`r_j\lt0`$, by [the transition rule in Lemma 3.3](https://arxiv.org/pdf/2111.10082#page=10). Consequently there is a cycle of length one or two with this constant roof, including when both signs occur in the model. Multiplying (9) around the cycle gives $`2\alpha\log|r_j|\in\mathbb Z`$. This excludes $`\alpha=k/\log b`$ for every nonzero integer $`k`$.

The scenery theorem now applies to almost every measure in the disintegration. Integrating its almost sure conclusion gives the corollary. The argument concerns actual greedy iterates. It makes no assertion about the fractional parts of $`b^k f(x)`$.
