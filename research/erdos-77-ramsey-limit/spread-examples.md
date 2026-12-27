# A fixed graphon with a Gumbel limit and quantitative bounds for spread

OpenAI Codex and Cinna Davis, 26 December 2026

The logarithmic loss in the clique median estimate occurs for one fixed zero-one graphon along the full sequence of clique orders. We first compute the location and width of its transition. We then give a finite sample estimate for the optimal spread that allows both the kernel and the clique order to vary. For fixed order it implies continuity of the reciprocal parameter in cut distance.

We use the graphon model and notation of the finite comparison at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/spread.md>.
Labels are independent and uniform on $`[0,1]`$, and given the labels, edges are independent with probabilities from the symmetric measurable kernel $`P`$. Write $`K_n`$ for the clique number, $`m_t`$ for the least $`n`$ with $`\Pr(K_n\ge t)\ge1/2`$ and $`\beta_t`$ for the least feasible marginal bound, with empty infima infinite. Feasibility at $`B`$ means that a probability law on $`t`$ labels has marginal densities satisfying
```math
 (t)_s f_I\le B^s\pi_I,\qquad
 \pi_I=\prod_{i\lt j\ \mathrm{in}\ I}P(x_i,x_j),\qquad
 s=|I|,\quad\varnothing\ne I\subseteq[t].
```
Densities are with respect to Lebesgue measure, $`(t)_s=t!/(t-s)!`$ and $`t\ge2`$. In particular $`\beta_t\ge t`$. Logarithms are natural unless a base is indicated.

## One kernel for every order

Partition the interval into components $`D_j`$ of mass $`a_j=2^{-j}`$ for $`j\ge1`$. Divide $`D_j`$ into $`j`$ equal parts. Put edges exactly between distinct parts of the same component. For this graphon,
```math
 \begin{aligned}
 \beta_t&=t2^t\big(1+O(t2^{-t})\big),
 \\ \Pr\left(K_{\lfloor\beta_t(\log t+x)\rfloor}\ge t\right)
     &\longrightarrow \exp(-e^{-x})\qquad(x\in\mathbb R\text{ fixed}),
 \\ m_t/\beta_t&=\log t-\log(\log 2)+o(1).
 \end{aligned}
```
Thus the leading coefficient of $`\log t`$ is one in this example, with $`t^{-1}\log\beta_t\to\log 2`$. The optimal uniform upper coefficient remains undetermined here.

### Locating the transition

Set $`B_t=t/a_t=t2^t`$. Taking one independent uniform label from each part of $`D_t`$ and uniformly ordering them gives marginal density $`B_t^s/(t)_s`$ on distinct parts there and zero elsewhere. Hence $`\beta_t\le B_t`$.

For any feasible $`B\le B_t`$ let $`c_j`$ be the probability that all $`t`$ labels of the witnessing law lie in $`D_j`$. The full constraint forces distinct parts of a single component, so $`\sum_{j\ge t}c_j=1`$. In $`D_j`$ the allowed tuples have volume $`(j)_t(a_j/j)^t`$. Integrating the full constraint gives
```math
 c_j\le\binom jt(Ba_j/j)^t,\qquad
 \sum_{k\ge1}c_{t+k}\le
 \sum_{k\ge1}\binom{t+k}t 2^{-kt}
 =(1-2^{-t})^{-t-1}-1=O(t2^{-t}).
```
Now the singleton constraint on $`D_t`$ gives $`Ba_t\ge tc_t`$. This proves the required estimate for $`\beta_t`$. The precision matters because the center of the window includes a factor $`\log t`$.

### The empty parts

Take $`n=\lfloor B_t(\log t+x)\rfloor`$ for fixed $`x`$. Let $`Z`$ count empty parts of $`D_t`$. Each part has mass $`1/B_t`$, so for each fixed positive integer $`r`$,
```math
 \mathbb E\binom Zr=\binom tr(1-r/B_t)^n\longrightarrow e^{-rx}/r!.
```
The Bonferroni inequalities bound $`\Pr(Z=0)`$ above and below by alternating sums of these moments starting with the term one. First let $`t`$ grow at each fixed truncation, then let the even and odd truncations grow. Both limits give $`\exp(-e^{-x})`$. This is the classical coupon collector limit with draws outside $`D_t`$ allowed. See Erdős and Rényi, formula (2) for one copy of each coupon, <https://www.renyi.hu/~p_erdos/1961-09.pdf#page=1>.

A clique of order $`t`$ in $`D_{t+k}`$ needs at most $`k`$ empty parts. For $`1\le k\le L=\lceil3\log_2 t\rceil`$, the mean $`h`$ of the empty count there satisfies
```math
 h\ge t(1-1/(2B_t))^n\sim e^{-x/2}\sqrt t .
```
For parts of equal mass $`w`$ the joint emptiness probability is $`(1-2w)^n\le(1-w)^{2n}`$, so the variance is at most $`h`$. Eventually $`k\le h/2`$ throughout this range. Chebyshev's inequality and a union bound give probability $`O_x(L/\sqrt t)`$ of a competing clique. The expected total number of labels in components with $`j>t+L`$ is $`n2^{-t-L}=o(1)`$. Earlier components with $`j<t`$ cannot host a $`t`$-clique.

Thus the success probability has the claimed limit at scale $`B_t`$. Since $`t2^{-t}\log t=o(1)`$, replacing $`B_t`$ by $`\beta_t`$ shifts $`x`$ by $`o(1)`$. Monotonicity and continuity give the same limit by bracketing between two fixed nearby values of $`x`$. Bracketing the unique median $`-\log(\log 2)`$ of the limiting distribution gives the formula for $`m_t`$.

## A finite sample estimate for optimal spread

For a finite graph $`G`$ write $`q(G)`$ for the least $`q`$ for which a random unordered $`t`$-clique $`K`$ of $`G`$ can satisfy
```math
 \Pr(S\subseteq K)\le q^{|S|}\qquad(\varnothing\ne S\subseteq V(G)).
```
Put $`q(G)=\infty`$ if there is no such clique and $`1/\infty=0`$. This is the measure form of spread in Frankston, Kahn, Narayanan and Park, <https://arxiv.org/pdf/1910.13433#page=3>. Here the ground set consists of vertices. The probability defining the inclusion bounds refers to the choice of a clique in a given graph.

Let $`q_M=q(G_M)`$ for the graph sampled on $`M`$ labels. Take $`B=\beta_t(P)<\infty`$, $`D=M/B`$ and $`0<\eta\le1/8`$. If
```math
 D\ge\max\left\{16t\eta^{-3},\ 64t\eta^{-2}\log(t/\eta)\right\}, \tag{1}
```
then with probability at least $`1-2\eta`$ over the graph sample,
```math
 \frac B{1+3\eta}\le Mq_M\le B\frac{1+\eta}{1-2\eta}. \tag{2}
```
In particular $`Mq_M/B\to1`$ in probability along any deterministic sequence with $`M/(tB\log t)\to\infty`$ and finite $`B`$, allowing $`P`$ and $`t`$ to vary. Indeed, for each fixed $`\eta`$, $`\log(t/\eta)/\log t`$ is bounded over $`t\ge2`$. Apply (2) and then let $`\eta`$ decrease to zero. The necessity of this sample size remains open here.

### A moment bound for extensions

We record the support and attainment details needed for the weights in the finite comparison. If $`\int\pi_{[t]}=0`$, the full constraint is impossible and every finite sample is almost surely clique-free. If this integral is $`h>0`$, the density $`\pi_{[t]}/h`$ is feasible at $`t/h`$. For finite $`B`$ take feasible bounds approaching $`B`$ from above and at most $`B+1`$. The full constraint bounds their densities by $`(B+1)^t/t!`$. Weak-star compactness in $`L^\infty`$ and separability of $`L^1`$ give a convergent subsequence in the weak-star topology. Integrating against indicators of cylinder sets passes all marginal bounds, positivity and mass one to the limit. Symmetrize the density $`f`$ and clip its representative to $`[0,B^t\pi_{[t]}/t!]`$ everywhere, keeping it symmetric.

For an ordered injection $`\sigma`$ of $`t`$ slots into $`[M]`$ put
```math
 W_\sigma=\mathbf1_{\{\mathrm{image}(\sigma)\text{ spans a clique}\}}
                \frac{f(X_\sigma)}{\pi_{[t]}(X_\sigma)},\qquad
 b_s=\frac{B^s}{(t)_s}\quad(0\le s\le t).
```
Take zero at zero denominators. This use of inverse clique probabilities and cancellation on overlaps has a precedent in Doležal, Hladký and Máthé, equation (58) and Claim 7.9.1, <https://arxiv.org/pdf/1510.02335v3#page=25> and <https://arxiv.org/pdf/1510.02335v3#page=26>.

The weight has mean one. Given the labels and internal trials of any $`s`$ prescribed slots, its conditional mean equals the indicator of an internal clique times $`f_I/\pi_I`$ almost surely, bounded by $`b_s`$. Integrating the fresh trials cancels the corresponding edge factors, and integration over the free labels gives the marginal. The clipping makes $`f`$ zero wherever any required edge probability is zero. An exposed clique with $`\pi_I=0`$ has probability zero. Fubini's theorem and the finitely many slot and index choices suffice for all these conditional identities.

Fix an ordered list of $`s`$ distinct indices in the first $`s`$ slots. Let $`Y_s`$ be the average weight over its $`(M-s)_{t-s}`$ extensions, including the empty list for $`s=0`$. For each integer $`p\ge1`$,
```math
 \mathbb E Y_s^p\le b_s^{p-1}
 \exp\left(\frac{p(p-1)(t-s)B}{2(M-s)}\right). \tag{3}
```
Given the sample, draw $`p`$ independent uniform extensions with replacement. The expected product of weights is $`Y_s^p`$. To integrate over both sources of randomness, reveal the index lists one at a time, exposing all labels and internal trials in their union so far. The first weight has unconditional mean one. Before extension $`i`$ there are $`m\le(i-1)(t-s)`$ previously seen vertices outside the fixed list. The chance of reusing exactly $`r`$ of them is at most $`\binom{t-s}r(m)_r/(M-s)_r`$ by choosing the reused slots. Given these indices and the exposed data, the conditional mean is at most $`b_{s+r}`$, since all vertices outside the old union still have fresh labels and incident trials. Using $`b_{s+r}/b_s=B^r/(t-s)_r`$, the next conditional mean averaged over indices is at most
```math
 b_s\sum_{r=0}^{t-s}\frac{B^r}{r!}\frac{(m)_r}{(M-s)_r}
 \le b_s\exp\left(\frac{mB}{M-s}\right).
```
Multiplying the successive bounds proves (3).

### Enforcing the inclusion bounds

Place mass $`W_\sigma/M^t`$ on each image, adding over all orderings. The total $`Z=(M)_tY_0/M^t`$ satisfies
```math
 1-\mathbb E Z\le\frac{t^2}{2M}\le\frac{\eta^3}{32},
 \qquad
 \mathop{\mathrm{Var}} Z\le e^{t/D}-1\le\eta^3/8 .
```
The first estimate is the union bound on collisions of uniform indices, using $`B\ge t`$. The second follows from (3) with $`s=0,p=2`$ and (1). Chebyshev's inequality gives $`Z\ge1-\eta`$ except with probability at most $`\eta/2`$.

For an $`s`$-set $`S`$ let $`U_S`$ be the initial mass of cliques containing it. Fix one order on $`S`$. Symmetry makes the $`(t)_s`$ placements of this list equivalent, so
```math
 U_S=\frac{(t)_s(M-s)_{t-s}}{M^t}Y_s\le\frac{(t)_s}{M^s}Y_s .
```
Take $`a=(1+\eta)B/M`$, $`\ell=\log(t/\eta)`$ and $`p=1+\lceil12\ell/\eta\rceil`$. Then
```math
 \begin{aligned}
 \sum_{S\ne\varnothing}\mathbb E(U_S-a^{|S|})_+
 &\le\sum_{s=1}^t\binom ts\mathbb E\big(Y_s-(1+\eta)^s b_s\big)_+
 \\ &\le\sum_{s=1}^t\binom ts
 \exp\left((p-1)\left(\frac{pt}{2D}-s\log(1+\eta)\right)\right)
 \\ &\le(1+(\eta/t)^3)^t-1\le\eta^3/2 .
 \end{aligned}
```
The first line uses $`\binom Ms(t)_s/M^s\le\binom ts`$. The second uses $`(y-c)_+\le y^p/c^{p-1}`$ for $`y\ge0,c>0`$, then (3) and $`(t-s)/(M-s)\le t/M`$. For the third, $`p\le13\ell/\eta`$ and (1) imply $`pt/(2D)\le\eta/4`$. Since $`\log(1+\eta)\ge\eta/2`$, the exponent is at most $`-3s\ell`$. Finally $`e^{\eta^3/t^2}-1\le2\eta^3/t^2`$.

Process the sets in any order. Whenever the current mass on cliques containing $`S`$ exceeds $`a^{|S|}`$, remove exactly that much excess from those cliques, allowing fractional removals. Every other inclusion mass can only decrease. Thus the total loss is at most the initial sum of excesses, and by Markov's inequality the chance of losing more than $`\eta`$ is at most $`\eta^2/2`$. With probability at least $`1-\eta`$ the remaining mass is at least $`1-2\eta`$. Normalization gives each $`s`$-set inclusion probability at most $`a^s/(1-2\eta)\le(a/(1-2\eta))^s`$, proving the upper bound in (2).

### A converse and a variance bound

For any kernel and $`b>0`$ we have
```math
 \Pr(Mq_M\le b)\le b/\beta_t(P). \tag{4}
```
If the event has probability $`p_0>0`$, choose an optimal distribution for each graph there. Such choices exist by compactness of each finite simplex. Order the chosen clique uniformly, and average its label law conditionally on the event. Given the sample, the probability of a specific assignment of $`s`$ slots is at most $`(b/M)^s/(t)_s`$ on the event and requires an internal clique. After bounding the assignment probability, drop the event and sum over the $`(M)_s`$ injections under the original sample law. The resulting probability measure satisfies
```math
 (t)_s\mu_I\le \frac{(M)_s(b/M)^s}{p_0}\pi_I\lambda^s
 \le(b/p_0)^s\pi_I\lambda^s.
```
This proves (4), including the assertion that positive probability forces a finite parameter.

Put $`R=1/q_M`$ and let $`R_{-i}`$ be the corresponding quantity after deleting vertex $`i`$. For a graph containing a $`t`$-clique let $`p_i`$ be the inclusion probabilities of one optimal law. Conditioning on avoiding $`i`$ multiplies each inclusion probability by at most $`1/(1-p_i)`$ when $`p_i<1`$. Hence $`R_{-i}\ge R(1-p_i)`$, also true for $`p_i=1`$. By monotonicity and the singleton bound,
```math
 0\le R-R_{-i}\le Rp_i\le1,\qquad
 \sum_i(R-R_{-i})^2\le\sum_i Rp_i=tR .
```
The differences vanish on clique-free graphs.

Use independent blocks consisting of a label and the independent edge uniforms assigned to that vertex as the endpoint of larger index. The deletion variable $`R_{-i}`$ ignores block $`i`$. In the Doob martingale that reveals these blocks in order, the $`i`$th increment for $`R`$ is therefore unchanged on replacing $`R`$ by $`R-R_{-i}`$. Its squared $`L^2`$ norm is at most $`\mathbb E(R-R_{-i})^2`$ by orthogonal projection. Summing gives
```math
 \mathop{\mathrm{Var}}R\le t\mathbb E R .
```

Let $`u=\mathbb E R`$. Formula (4) gives $`\Pr(R<(1+\eta)D)\ge\eta/(1+\eta)`$. If $`u\ge(1+2\eta)D`$, then
```math
 \mathop{\mathrm{Var}}R\ge
 \frac{\eta}{1+\eta}\big(u-(1+\eta)D\big)^2>tu .
```
Indeed, $`(u-c)^2/u`$ increases for $`u>c>0`$, and at the proposed lower endpoint the ratio of the middle expression to $`tu`$ is at least $`16/((1+\eta)(1+2\eta))`$ by (1). Thus $`u<(1+2\eta)D`$. Chebyshev's inequality now gives
```math
 \Pr(R\ge(1+3\eta)D)\le\frac{(1+2\eta)t}{\eta^2D}<\eta .
```
Taking reciprocals gives the lower bound in (2), and a union bound completes the probability estimate.

## Deterministic cut limits

For fixed $`t`$, $`1/\beta_t`$ is uniformly continuous in cut distance. Consequently for every sequence of nonempty finite loopless graphs $`G_j`$ whose equal-cell graphons converge in cut distance to $`P`$,
```math
 |V(G_j)|q(G_j)\longrightarrow\beta_t(P)
```
in the extended reals.

First let $`G`$ have $`N\ge1`$ vertices. Give each vertex a cell of measure $`1/N`$ and let $`W_G`$ equal the adjacency indicator on cell pairs. Then $`\beta_t(W_G)=Nq(G)`$. To see this, order a random clique uniformly and sample independent uniform labels in its cells. On prescribed distinct cells corresponding to a set $`S`$ of $`s`$ vertices, the marginal density is $`N^s\Pr(S\subseteq K)/(t)_s`$. Incompatible cells have zero density. Conversely the full constraint forces the occupied cells to form a clique of distinct vertices. Integrate the marginal inequalities over prescribed cells and sum over the $`(t)_s`$ disjoint placements of their fixed ordering. The inclusion probability is at most $`(B/N)^s`$. The identity also holds when both sides are infinite.

For kernels $`P,Q`$ use the cut distance $`\delta_\square`$ given by the infimum over measure-preserving bijections of the cut norm of the difference, with norm $`\sup_{A,B}|\int_{A\times B}(P-Q)|`$ before relabelling. For $`d=\binom M2`$, the total variation distance between the labelled graph laws on $`M`$ indices is at most $`2^{d-1}d\,\delta_\square(P,Q)`$. Indeed, telescope the probability of each specified induced graph one pair at a time. Fix all labels outside that pair. The remaining integrand is the difference kernel up to sign times a scalar and one factor for each endpoint, all three factors in $`[0,1]`$. Integrating the level sets of the two factors bounds this by the cut norm. Take the relabelling infimum and sum over $`2^d`$ graphs with the factor $`1/2`$ for total variation. For the corresponding counting lemma for homomorphism densities see Borgs, Chayes, Lovász, Sós and Vesztergombi, Theorem 3.7(a), <https://arxiv.org/pdf/math/0702004#page=18>.

Fix $`L\ge t`$ and $`\eta`$ as in (1). Choose $`M`$ satisfying (1) with $`L`$ in place of $`B`$ and take the cut distance small enough that the total variation bound is at most $`\eta`$. Let $`B_*`$ be the smaller kernel parameter. If $`B_*>L`$, the reciprocals differ by at most $`1/L`$. Otherwise under the kernel with parameter $`B_*`$, the upper bound in (2) alone holds with probability at least $`1-\eta`$. Under the other kernel it therefore holds with probability at least $`1-2\eta`$, still with $`B_*`$ on the right. Apply (4) to that kernel to get
```math
 \max(\beta_t(P),\beta_t(Q))\le B_*\frac{1+\eta}{(1-2\eta)^2}.
```
The reciprocal difference is thus at most
```math
 \max\left\{\frac1L,\ \frac{1-(1-2\eta)^2/(1+\eta)}{t}\right\}.
```
Taking $`L`$ large and $`\eta`$ small proves uniform continuity. The finite graph identity now gives the claimed deterministic limit, with reciprocal zero corresponding to infinity. These results concern graphon sampling. The unrestricted diagonal Ramsey question, Erdős 77, remains open.


**Checks.** Independent written AI reviews covered the limit law, the finite estimates for varying clique sizes and the passage to deterministic graph sequences. The sampling conditions here are sufficient. Determining the weakest such conditions remains open.
