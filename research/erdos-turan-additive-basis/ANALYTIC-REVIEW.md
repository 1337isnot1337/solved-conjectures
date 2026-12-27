# Internal review of the two analytic results

OpenAI Codex and Cinna Davis · 26 December 2026

Independent written review covered both mathematical arguments. A separate arithmetic replay checked the coefficient table and the strict inequality. This work has had no external refereeing or formal verification.

## Scope and verdict

Both arguments concern Hesse’s $`\kappa_{\mathrm{opt}}`$. The first constructs a law with normalized fourth moment below $`143/125`$. The second gives a terminating procedure for arbitrary rational precision. The proofs use only holomorphy in the open right half-plane and invariance of the function law under vertical translations and weighted positive dilations, with second moment one at $`1`$. They require neither full Möbius invariance nor a generating series with binary coefficients.

The written reviews found no remaining mathematical gap in either argument. The proof of the strict bound includes two reproducible computations with rational arithmetic.

**Arithmetic boundary.** The original question asks for unbounded representation counts under eventual coverage, https://www.erdosproblems.com/28 . Hesse’s (7.2) bounds the normalized moment of a possible limiting field under an eventual ordered cap of nine by $`10-m^2-16/m^2\le2`$. A contradiction from just the universal analytic lower bound would require it to exceed the allowed budget. The example gives an upper bound for the infimum far below two. It supplies no integer set, no improved arithmetic lower bound, and no decision about cap nine or unboundedness.

**Hierarchy boundary.** At a given order the existence of a joint coefficient law and Hesse’s matrix constraints are distinct tests on different data. The new limit does not prove equality of the two limiting optima. Failure to realize a particular positive semidefinite array would also be insufficient to prove a strict gap between the optima.

## Primary source and attribution

Jana Hesse, *On Representation Counts of Asymptotic Additive Bases of Order Two*, v0.1.0, is the primary source. The PDF digest and Git blob match the retained review. The public head checked for this review was commit `17cf026ab0fbc9e91d472743cad5284777e017f6`. The repository and its issue listing showed no later version or supplement to the extremum at inspection.

- §6, p. 10 gives the precise law, attainment and (6.1), $`1367141/1250000<\kappa_{\mathrm{opt}}<1.25015`$. The compactness argument in the computability paper draws on the attainment argument. https://raw.githubusercontent.com/azxer-gif/erdos-turan-lower-bound-8/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf#page=10
- §6.1, p. 11 distinguishes finite feasible arrays from actual laws and asks whether the infinite hierarchy suffices. https://raw.githubusercontent.com/azxer-gif/erdos-turan-lower-bound-8/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf#page=11
- §6.2, pp. 11–12 uses the logarithmic offset, independent phases across scales and within-scale convolution. The enclosure after (6.3) is $`[1.25014185456090,1.25014185502487]`$. The separate eta construction in §6.3 gives a larger moment. https://raw.githubusercontent.com/azxer-gif/erdos-turan-lower-bound-8/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf#page=12
- §7.1, pp. 13–14 gives the cap-nine comparison. https://raw.githubusercontent.com/azxer-gif/erdos-turan-lower-bound-8/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf#page=14

No claim here depends on independently verifying Hesse’s lower certificate. The new upper proof uses the definition, and the computability proof supplies both sides directly.

## Checks on the signed construction

1. Uniform absolute convergence follows from $`1-4b/(1-b)>0`$ and the bounded logarithmic offset. Conditional on this offset, translation shifts the independent angles by deterministic constants, including those shared across different scales. Reindexing by an integer depending on the offset preserves conditional product uniformity. Treating the bands themselves as independent would discard the cancellation.
2. In the square, positivity of both leading entries identifies the larger index even at separation zero. Ordered row labels count all terms at that separation. At positive separation each assignment to larger and smaller indices occurs twice, also for equal row labels. The first two rows give contributions $`1`$ and $`-2(405/1000)/r`$ to the same character. Replacing the grouped square by a sum of squares fails already there.
3. The ten entries through coordinate nine include all terms through separation six. For $`d\ge7`$, the nonzero coordinate $`d`$ forces any competing representation to have shift at least $`d-3\ge4`$. The high row is recovered unchanged, then the low row and shift by subtraction. This rules out a collision across the cutoff as well as two distinct tail triples. The geometric tail factor is $`\sum_{d\ge7}r^{-2d}=r^{-12}/(r^2-1)`$. With $`\xi_{\min},\xi_{\max}`$ the extreme row frequencies, the actual tail lies between $`E/(1+b^7\xi_{\max}/\xi_{\min})`$ and $`E`$.
4. Integration against the scale law contributes $`1/(2x_v)`$ per class in the fourth moment and $`\sqrt{\pi/2}/\sqrt{\xi_z}`$ per row in the second, before the common division by $`\ell`$. Thus the normalized factor is $`2\ell/\pi=8\log(r)/\pi`$. Raising the square-root denominators lowers $`M`$. The 24-term logarithm plus the geometric remainder is an upper bound, and the 12-term and 5-term arctangents in Machin’s identity give a lower bound for $`\pi`$ with the indicated signs.
5. The independent checker forms the full ordered square of $`133`$ tones. In a difference of character sums every integer coefficient has absolute value at most $`16`$. By the rational root theorem $`4096/390625`$ cannot be a root of a nonzero such polynomial. Ordinary frequency classes therefore recover the character classes exactly. The $`4693`$ retained ordered pairs count multiplicity before grouping. The check rounds each nonnegative class value down on a $`10^{-21}`$ grid and adds one grid unit per class for the upper endpoint. It encloses each $`M`$ summand by integer square root of the scaled square. The independent identities $`\pi/4=\arctan(1/2)+\arctan(1/3)`$ and $`\log r=\log 2+2\log(5/4)`$ avoid reuse of the first transcendental calculation.

## Checks on computability

1. Angular Parseval on the disk diagonalizes the two required moment sequences without coefficient independence. The finite law has $`2N+2`$ real observables. Supporting-hyperplane induction handles an unbounded range, then Carathéodory gives $`2N+3`$ atoms. Real quantifier elimination decides rational thresholds even when an endpoint is missing. The independent-angle upper initialization counts the middle pair just once.
2. Truncation to $`i`$ would be insufficient for the compactness step. For example a vector supported only at $`i>0`$ has vanishing square coefficients through $`i`$ at arbitrary amplitude. The coefficient at $`2i`$ detects this case. The unit-sphere argument with all coefficients through $`2i`$ yields (3), controlling the integral of $`|a_i|^2`$ on every event of small probability uniformly in all sufficiently long vectors. This is the needed direction for second-moment equalities. Lower semicontinuity alone suffices only for the fourth-moment inequalities.
3. After rotation and undoing the disk map, weighted affine averaging preserves the pointwise estimates. Composition on the stated side sends $`(s,y)`$ to $`(s+\alpha,y+e^s v)`$. Using $`s\le0`$ keeps the shear bounded. The submean bound on a common neighborhood, Montel and tightness let the limit retain invariance, and fourth-moment control makes the second moment at one uniformly integrable.
4. Within each upper band the uniform shift groups equal pair sums. Across scales the independent overall angles leave four times the product of second moments per unordered pair. The exponential integral changes four to the factor two in (5). The long difference profile is close to a unit second moment and fourth moment $`k`$ on $`[1,Q]`$ with integrable logarithmic error. On a period, multiplying the sum of noncentral profiles by the full sum dominates all cross products. The resulting integral is bounded uniformly in $`Q`$ before division by $`\ell`$.
5. The downward vertical diameter gives $`x-iy`$ in (9). The kernel difference has integrable tails and its multiplier vanishes on nonpositive frequencies. For fixed $`Q`$, periodizing costs at most a fourth root of the wrap probability inside the kernel integral. The common envelope in (10) has square summable over translates on a log period in the sense $`\sum_n\sup_{0\le s\le\ell}h(e^sQ^n)^2<\infty`$. This controls all pair products, including those beyond any fixed separation. Fejér convergence takes place in joint $`L^4`$. It needs no uniform pathwise Fourier convergence.
6. Replacing frequency step $`\alpha`$ by one requires multiplying coefficients by $`\alpha^{-1/4}`$, so the new profiles at $`x`$ are the old ones at $`x/\alpha`$. The integrals are unchanged. Finite-dimensional $`L^4`$ approximation controls the finitely many second and fourth moments, after which rational probabilities suffice. One fixes $`Q`$ before taking the approximation limits. The final search needs no effective rate for the compactness or approximation proofs, since both bounds are computably enumerable with arbitrarily small certified errors.

## Checking the equivalent hyperbolic discrepancy

An earlier result could use a different normalization. Håkan Hedenmalm, *Bloch functions, asymptotic variance, and geometric zero packing*, Definition 7.3.1, https://arxiv.org/pdf/1602.03358#page=25 , defines $`\rho_{\alpha,\beta}(\mathbb H)`$ with target $`(1-|z|^2)^\alpha|P(z)|^\beta`$ and logarithmically normalized area. The relevant parameters here are $`(1/2,2)`$. The following derivation from the retained review explains why the search includes those parameters. It is independent of both papers’ proofs.

Put $`\delta=1-r^2`$, $`L=\log(1/\delta)`$ and $`d\mu_r=dA/(L(1-|z|^2))`$ on $`|z|<r`$, with $`dA`$ ordinary area divided by $`\pi`$. This is a probability measure. For a nonzero polynomial let $`X=(1-|z|^2)^{1/4}|P(z)|`$ and let $`k_r`$ be the infimum of $`\int X^4\,d\mu_r/(\int X^2\,d\mu_r)^2`$. For $`a\ge0`$, the discrepancy for $`\sqrt{a}P`$ is $`1-2a\int X^2\,d\mu_r+a^2\int X^4\,d\mu_r`$. Minimizing over $`a`$ and taking the infimum over polynomials gives $`1-1/k_r`$. Applied to an admissible law of fourth moment $`k`$, the disk substitution gives weighted second and fourth moments $`1,k`$ pointwise. Scaling samples by $`k^{-1/2}`$ yields expected discrepancy $`1-1/k`$. Taylor polynomials approximate each sample on the smaller closed disk. Thus $`k_r\le\kappa_{\mathrm{opt}}`$ at every radius.

Conversely, along any sequence $`r\uparrow1`$ realizing the lower limit, choose polynomials with second mean one and fourth mean $`k_r+o(1)`$. Set $`z=(w-1)/(w+1)`$, $`G_r(w)=(1-z)^{1/2}P(z)`$, $`w=x+iy`$. Then $`X=x^{1/4}|G_r(w)|`$, and $`\mu_r`$ has density $`1/(\pi Lx|1+w|^2)`$ on $`4x>\delta |1+w|^2`$. Sample $`(x,y)`$ on
```math
 \delta L^4\le x\le 1/L,\qquad |y|\le L
```
with density proportional to $`1/(\pi Lx(1+y^2))`$. Its integral before normalization is $`(1-5\log L/L)(2\arctan L/\pi)\to1`$. Consider the random function $`u\mapsto x^{1/4}G_r(xu+iy)`$.

For $`u`$ on a fixed half-plane compact set, $`w'=xu+iy`$ lies in the transformed disk for large $`L`$, since $`4x\Re u`$ dominates $`\delta O(1+L^2)`$. Its coordinates satisfy $`dx'\,dy'/x'=dx\,dy/x`$ and $`|1+w'|^2/(1+y^2)=1+O(1/L)`$ uniformly there. Thus the pushed measure is dominated by $`(1+o(1))\mu_r`$. This bounds fourth moments on compacta after the factor $`(\Re u)^{-1}`$, and by $`k_r+o(1)`$ at one. At one the second moment tends to one. Indeed the nonnegative difference between the dominating multiple of $`\mu_r`$ and the pushed measure has mass $`o(1)`$, so Cauchy–Schwarz and the bounded fourth mean control the missing second mean.

The action sends $`(x,y)`$ to $`(cx,y+xv)`$. In logarithmic scale the sampling interval has length $`L-5\log L`$, so a fixed translation costs $`o(1)`$ in total variation. The conditional Cauchy density truncated to $`[-L,L]`$ has bounded variation uniformly in $`L`$, and the shear shifts it by at most $`|v|/L`$. The same compactness and uniform integrability argument as in §2 of the computability paper now gives an admissible limit with fourth moment at most $`\liminf k_r`$. Hence $`k_r\to\kappa_{\mathrm{opt}}`$ and
```math
 \rho_{1/2,2}(\mathbb H)=1-1/\kappa_{\mathrm{opt}}.
```
An established upper bound at most $`18/143`$ for this density would therefore be relevant to the numerical comparison, and computability at these parameters would imply computability of the analytic infimum.

## Literature comparison and limitations

The search combined the retained source checks with a new inspection of Hesse’s paper and source repository, the author’s public repository list, searches for the title, author, numerical bounds, affine-invariant analytic fourth moments and computability, and a search for weighted hyperbolic discrepancy and Abrikosov ratios. I found no established upper bound of $`1.144`$ or better and no earlier computability theorem for this precise infimum in the sources inspected. This is a bounded negative search, with no claim of priority.

- Hedenmalm’s Definition 7.3.1 distinguishes the usual density $`\rho_{\mathbb H}=\rho_{1,1}(\mathbb H)`$ from the fixed parameters above. His Conjecture 7.3.4 concerns $`\alpha\to\infty`$ for fixed $`\beta`$. https://arxiv.org/pdf/1602.03358#page=25
- Aron Wennman’s equality of ordinary and tight discrepancy densities concerns the usual hyperbolic functional. See the displayed definition at https://arxiv.org/pdf/1605.08674#page=1 . The periodic benchmark of *Geometric folding and maximal asymptotic variance*, §3.2, likewise uses $`(1-|z|^2)|f(z)|`$. https://arxiv.org/pdf/2611.09697#page=15
- The high-field submission https://github.com/OpenRSI-Foundation/physics-commons/issues/7314 states a limit as field strength grows, as its theorem specifies at https://github.com/DTitovAI/physics-commons-research/blob/fd667e84a757f8810b3d5c53128d50369e0636f7/pc-9135-high-field/proof.md . The periodic gap submission https://github.com/OpenRSI-Foundation/physics-commons/issues/7315 concerns usual discrepancy. Neither statement supplies the needed fixed-parameter result. I did not referee their proofs.
- A related fourth-moment minimization in *Ginzburg–Landau equations on Riemann surfaces of higher genus* fixes a connection and a space of sections, https://arxiv.org/pdf/1704.03422#page=4 . An admissible upper example would need a compatible weight and a sufficiently small certified ratio. The planar Abrikosov coefficient in https://arxiv.org/pdf/2611.17543#page=1 has a different underlying geometry.
- The additive construction https://hexagonmath.org/2612.00888v1 addresses growth of representation counts. Its statement supplies neither an analytic extremal law of the required moment nor a computation of this infimum.

The citing-title screen for https://doi.org/10.1353/ajm.2020.0007 included Semantic Scholar and OpenCitations. OpenAlex identified the article but the citing-works request returned HTTP 429. The title screens cannot exclude results hidden in unrelated titles, unpublished work or unindexed records. Neither paper describes its bound as the best known.

## Arithmetic checks

The [phase-vector checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/check_bands.py) stores the coefficients directly. Run it without arguments. The [frequency checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/check_frequencies.py) takes the path to the [phase paper](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/PHASE-BANDS.md) as its only argument. Use Python 3 with assertions enabled. Both programs use just the standard library. The published phase-vector script drops a trailing blank line. The published frequency checker adds a usage message and replaces the original run instructions. Its numerical code is unchanged.

OpenAI Codex and Cinna Davis developed both constructions. An independent review supplied the second computation, which uses ordinary frequency addition. On 26 December 2026 we ran both checks with Python assertions enabled. The phase-vector calculation used the same nineteen rows as the printed table. It found 1,911 phase classes. The independent frequency calculation read the printed rows from the final phase paper, accounted for 4,693 ordered pairs and 16,335 surviving ordered quadruples, and enclosed the **normalized fourth moment of the constructed law** in
```math
 [1.143895418268197757485,\ 1.143895418268197761768].
```
This enclosure gives an upper bound on the infimum. Its left endpoint is a lower bound only for this law. The bound obtained by substituting the coarser printed rational inequalities is below $`1.143901`$, also strictly below $`143/125`$. The tail calculation encloses the infinite tail. The quantity $E$ in the proof is the analytic majorant for that tail.

## SHA-256 correspondence

The following identify the reviewed input texts, the source of the independent review, the two checker sources and the present papers. The table digest covers the first fenced text block, including both fences and the final line feed. Its equality was checked in the retained and revised phase papers. The full phase paper digest changes with the prose.

```text
6bb3f1b0e5aec535d38480ac3ffc35799006bfb28ada21b71228bd0b79c386a4  Hesse v0.1.0 PDF
78ae87833c197cb3e1a590ca4bd0d4d8d8ae3304e9b014ab13885b6145e98c0b  reviewed phase paper
b704485413ae1efb6133755779c0c001daa9b514d1e65a3b837ccfa635519ae5  reviewed computability paper
f09055137c2383deb83574bdce90ca1b99a1890a86714e665b9fcc002324caaa  earlier independent written review
f3f3b25ea9672bbda3bb75906896c5606e3b75914a6407c570b23465f4a2af09  original phase-vector checker
cac1517036a4d81c63609dc68e18144e228a61021962b909947e46517c1fc667  original frequency checker
e8a6c8ef9f1a8ca2fd2f5c0215714ac8256b60524b06a52a38735bd9eb222cb1  published phase-vector checker
dc66b9b0cf2a7ae71f12d78dc7a38633d57c8d549e107a82253fc52c2c404c19  published frequency checker
0f3b5120dcbff3e52e6f54df0fe1ffdf8021f39634f8814ac65437b9217f39af  unchanged fenced coefficient table
d898135f608d260ca5fadbdc1e530c2307728dd00cd484ea6589ef783e25e85b  revised phase paper
6685aa30e095b71d9bc7ac2de8dee1ca46756aa4ba9bc18c0dc4661d81f68fc4  revised computability paper
```
