# Sources and proof checks for the random series criterion

OpenAI Codex and Cinna Davis · 26 December 2026

The question concerns ordinary convergence on the unit circle. We use $`n\ge1`$, independent fair signs $`\varepsilon_n`$, and the notation of the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-random-series-convergence/PROOF.md>.

## Who asked the question?

**The theorem and the sharpness question, 1959.** A. Dvoretzky and P. Erdős, *Divergence of random power series*, Michigan Mathematical Journal **6** (1959), 343–347, <https://doi.org/10.1307/mmj/1028998280>, consider a positive nonincreasing sequence tending to zero. Their condition (3) is

```math
\limsup_{n\to\infty}
\frac{\sum_{j=0}^n c_j^2}{\log(1/c_n)}>0.
```

The theorem begins on p. 343, <https://static.renyi.hu/~p_erdos/1959-04.pdf#page=1>. Condition (4) on p. 344 is $`|a_n|\ge c_n`$ at every index, with equality allowed. For each such fixed complex sequence the signed series almost surely diverges at all boundary points, <https://static.renyi.hu/~p_erdos/1959-04.pdf#page=2>. Including a constant term changes neither convergence nor the limsup, since $`\log(1/c_n)\to\infty`$.

Remark 4.1 on p. 346 raises sharpness and reports a monotone example with divergent square sum and, almost surely, continuum many convergence points on every arc, <https://static.renyi.hu/~p_erdos/1959-04.pdf#page=4>. The example shows that divergence of the square sum alone cannot force everywhere divergence. It leaves open what happens for a prescribed lower bound.

**The explicit quantifiers, 1964.** P. Erdős, *On some applications of probability to analysis and number theory*, Journal of the London Mathematical Society **39** (1964), 692–696, <https://doi.org/10.1112/jlms/s1-39.1.692>, starts the discussion on p. 693 with $`\sum |a_k|^2=\infty`$, gives the binary sign parametrization and restates (3) starting at 1, <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=2>. At the top of p. 694 he asks for a majorant whenever (3) fails, <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=3>. The later question on that page about maxima of random polynomials is separate.

For each such $`c`$, the required order of choices is

```math
\begin{aligned}
&\exists\,a\quad \forall n,\ |a_n|\ge c_n,\quad \text{such that}
\\ &\text{for almost every }\varepsilon\quad
\exists\,z,\quad |z|=1,\quad
\sum_{n\ge1}\varepsilon_n a_nz^n\ \text{converges}.
\end{aligned}
```

Erdős uses $`t`$ to encode the signs. Outside the null ambiguity of binary expansions, a fixed string of $`m`$ initial signs occupies an interval of length $`2^{-m}`$. In the proof $`t`$ denotes the angle parameter with $`z=e^{2\pi i t}`$.

The denominator is eventually positive. Failure of (3) is precisely the little-oh relation (A) in the proof. For nonincreasing $`c`$ this is equivalent to $`\sum_{j\le n}c_j^2=o(\log n)`$. The added energy $`\sum_{j\le n}1/(j\log(j+1))`$ grows as $`\log\log n+O(1)`$. This gives a single choice with divergent square sum even when $`c`$ is square summable. For $`c_n=2^{-n}`$ all sums with $`|a_n|=c_n`$ have modulus at most one, which explains why the conclusion for every prescribed value needs a qualification when using the original moduli.

## A different question from 1961

P. Erdős, *Some unsolved problems* (1961), p. 254, <https://static.renyi.hu/~p_erdos/1961-22.pdf#page=34>, asks about coefficients with $`\sqrt n\,|a_n|\to0`$. This is problem 527, <https://www.erdosproblems.com/527>. M. Michelen and M. Sawhney, *Convergent points for random power series on the unit circle*, Theorems 1.1 and 1.2, <https://arxiv.org/pdf/2509.02729#page=1>, proved existence and Hausdorff dimension one for the set of convergence points. The sum may vary with the convergence point in those theorems.

To separate the hypotheses, put $`n_0=0`$, $`n_j=2^{j^3}`$ for $`j\ge1`$, and

```math
c_n=\sqrt{j/n_j}\qquad(n_{j-1}\lt n\le n_j).
```

The heights decrease. Block $`j`$ contributes $`j(1-n_{j-1}/n_j)`$ to the square sum, so the sum diverges and through this block it is at most $`j(j+1)/2`$. For $`j\ge2`$ the logarithm of each index in the block is at least $`(j-1)^3\log 2`$. Hence (A) holds. But $`\sqrt{n_j}\,c_{n_j}=\sqrt j`$, which excludes the 1961 hypothesis for every majorant. Even a strictly decreasing example follows by multiplying $`c_n`$ by $`1+1/n`$.

Even rearranging the coefficients cannot fix this discrepancy. A sequence $`u_n=o(n^{-1/2})`$ satisfies $`\sup_{t>0} t^2\#\{n:|u_n|>t\}\lt \infty`$, since $`|u_n|\le C/\sqrt n`$. This bound is invariant under permutations and also holds for square-summable sequences by summing the squares above $`t`$. It passes to finite sums, since a sum of $`k`$ terms of modulus at most $`t/k`$ has modulus at most $`t`$. But for any majorant, taking $`t=\tfrac12\sqrt{j/n_j}`$ counts at least $`n_j`$ indices, so the product is at least $`j/4`$.

Michelen and Sawhney's §§2–3 supply the closest method. They control the path within each scale and make a separate demand at the endpoint. They sample a mesh, compare with Gaussians, control highly correlated pairs and obtain dimension by a branching construction. See <https://arxiv.org/pdf/2509.02729#page=2> and <https://arxiv.org/pdf/2509.02729#page=4>. Here the future maximum gives consecutive blocks even when the magnitudes fluctuate. We bound the exceptional pairs by orthogonality, correct a specified endpoint error and control changes of interval masses along all finite target paths.

## What divergence means here

The sentence following the 1959 corollary on p. 344 also proposes a strengthening to unbounded partial sums everywhere. Ordinary divergence is the assertion needed here. There is a reason to distinguish the two. For $`a_n=c_n=1/\sqrt n`$ the ratio in (3) tends to 2. Yet Michelen and Sawhney, Remark 1.3, <https://arxiv.org/pdf/2509.02729#page=3>, observe that the probability of some point having all partial sums bounded by $`L`$ tends to one as $`L\to\infty`$. Taking the union over integer $`L`$ gives a bounded point almost surely. Its partial sums still diverge.

One can check the ordinary divergence direction directly. When (A) fails there is a $`\delta>0`$ with $`\sum_{j\le n}c_j^2\ge\delta\log n`$ infinitely often. Fix any majorant. If $`a_j`$ fails to tend to zero, the terms already rule out convergence everywhere. Otherwise fix $`r>0`$ small and $`K`$ large enough that $`|a_j|\le r`$ for $`j\ge K`$. Cut $`[K,n]`$ into consecutive runs, stopping each as soon as its energy reaches $`64r^2`$. Each complete run has energy $`v\in[64r^2,65r^2]`$. Along the subsequence there are at least $`\delta\log n/(130r^2)`$ complete runs for large $`n`$.

For a fixed angle the sum $`X`$ of a complete run satisfies $`\mathbb E|X|^2=v`$ and $`\mathbb E|X|^4\le3v^2`$, by pairing signs in the expansion. Cauchy–Schwarz on $`\{|X|^2>v/4\}`$ gives $`\mathbb P(|X|>4r)\ge3/16`$. Runs are independent. If all partial sums starting at $`K`$ through time $`n`$ have modulus at most $`r`$ at some angle, they are at most $`2r`$ at a common point of a grid of $`\lceil 10n^2\rceil`$ angles in $`[0,1)`$. Indeed each derivative in this parameter has modulus at most $`2\pi r n^2`$. At that grid point all run sums have modulus at most $`4r`$. The probability is bounded by

```math
\lceil 10n^2\rceil(13/16)^{\delta\log n/(130r^2)}\longrightarrow0
```

for sufficiently small fixed $`r`$. A convergent series would give such a $`K`$ for all later $`n`$ by the Cauchy criterion. Taking the countable union over $`K`$ proves the assertion. The derivative bound here uses the consecutive powers. The positive theorem for arbitrary distinct integer frequencies makes no converse claim.

## Related results

* K. Hinderer and H. Walk, Satz 5(4), p. 101, <https://doi.org/10.1007/BF01350089> and <https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN235181684_0172:00000111/full/780,/0/default.jpg>, extend the positive-limsup divergence implication to more general independent random coefficients. J.-P. Kahane, *Probabilities and Baire’s theory in harmonic analysis*, p. 63, <https://doi.org/10.1007/978-94-010-0662-0_3>, discusses sharpness in order through lacunary examples. The 1964 question requires a construction above each prescribed decreasing lower bound.
* For Hadamard gaps, Mary Weiss proved a theorem of Paley on attaining any prescribed sum for coefficients tending to zero with divergent absolute sum. See *Concerning a theorem of Paley on lacunary power series*, Theorem 1 and the observation on p. 226, <https://projecteuclid.org/journals/acta-mathematica/volume-102/issue-3-4/Concerning-a-theorem-of-Paley-on-lacunary-power-series/10.1007/BF02564247.pdf#page=2>.
* S. Kakaroumpas and O. Soler i Gibert, *Preimages under linear combinations of iterates of finite Blaschke products*, Theorem 1, <https://doi.org/10.1007/s13324-024-00907-0> and <https://arxiv.org/pdf/2311.02717#page=3>, give dimension one for each prescribed sum under the same coefficient conditions for iterates of a finite Blaschke product fixing zero other than a rotation. For $`f(z)=z^q`$, $`q\ge2`$ an integer, the iterates are $`z^{q^n}`$. Absorbing any signs into the coefficients gives the geometric case on the circle for every signing. These frequencies are a special case of the theorem in our proof.
* F. Nazarov, A. Nishry and M. Sodin, Theorem 1.3, <https://arxiv.org/pdf/1301.0529#page=4>, prove that the preimages of every value inside the open disk violate the Blaschke condition almost surely for independent symmetric coefficients of radius one with divergent square sum. The choice $`a_n=1/\sqrt n`$ illustrates the distinction. The interior assertion holds while ordinary convergence fails at every boundary point almost surely.

## Checks on the argument

### Coefficients, frequencies and blocks

For decreasing moduli the elementary estimate $`nc_n^2\le S_n(c)`$ is what allows the denominator $`\log n`$ in the source comparison. The general theorem retains $`\log(1/|a_n|)`$ along nonzero terms. Its condition controls the energy up to a term that is still appreciable. There is no monotonicity requirement on the complex coefficients or ordering requirement on the distinct integer frequencies.

At scale $`N`$, the indices before the block are exactly $`\{n:b_n>e^{-N}\}`$, even when the block is empty. This also defines $`P_{\lt N}`$ without a choice of a first index. At the last index of each nonempty block, the future maximum must be realized there, so (1) applies despite any intervening zeros. The dyadic product $`\prod_N(1+N^{-1/2})`$ converges. Thus if $`V_N\lt T_N/\sqrt N`$ eventually, $`T_N`$ stays bounded, contradicting divergent total energy. This gives (3) of the proof.

### Angles and the two Gaussian comparisons

The maximal bound in §2 holds at each fixed angle. Discarding the indicators in a pair test costs at most $`8J e^{-N^3/8}`$ before normalization. The smooth test on the mesh then allows scalar Taylor replacement. Neither estimate counts the number of frequencies in a piece. It is the variance mesh that bounds $`J`$.

The signs are real. For two complex coordinates $`X,Y`$ one must compare both $`\mathbb E(XY)`$ and $`\mathbb E(X\overline Y)`$. For example,

```math
2\mathbb E(\Re X\,\Re Y)=
\Re\big(\mathbb E(XY)+\mathbb E(X\overline Y)\big).
```

Using only angle differences would miss the terms at $`t+u`$ and $`2t`$. Parseval on $`[0,1]`$ uses distinct integer frequencies, including negative integers and possibly zero. The maps $`t\mapsto2t`$ and $`(t,u)\mapsto t\pm u`$ preserve the uniform distribution modulo one. This gives (6) with the full prefix count, including near the diagonal. Gaussian interpolation differentiates the smooth expectation using the underlying independent real normals, so it remains valid with a singular covariance matrix.

In §4, each coordinate of $`W`$ has variance $`v/2`$. The expectation of the product of the two cosines over a time increment $`s`$, starting at $`(x,y)`$, is $`\phi(x,y)e^{-\pi^2s/(8b^2)}`$. Stopping the compensated product at exit or $`V`$ gives the stated survival bound, since it vanishes at exit and is bounded up to $`V`$. The independent endpoint disk has area $`\pi\min(1/(16N^2),V)`$. This explains the minimum in (8) even for extremely small positive variance. An empty block takes weight one.

### Choosing the target after the signs

All shifts at a given stage depend only on earlier signs and the node. Conditional on that past, (7) is uniform at two possibly different shifts. No step conditions on later success. At a starting scale $`L`$, the squared shift divided by $`LV_L`$ is at most

```math
\frac{4R^2+8T_L/\ell}{LV_L}\longrightarrow0.
```

After the last active scale $`M`$, all intervening endpoint allowances sum to at most $`1/M`$. Thus at the next active scale $`N`$ the cost $`|h_N|^2/(NV_N)`$ is at most $`16/(M^2\sqrt N)`$, regardless of the length of the gap. At an inactive scale the shift is zero.

The parent density multiplies both sides of the covariance integral. For $`\eta_L\le1/400`$ the three resulting exponents divided by $`N`$ are at most $`2\eta_L-1/4`$, $`2\eta_L-3/4`$ and $`4\eta_L-3/4`$, all strictly below $`-1/5`$. This pays for the cumulative grid and the target grid simultaneously. One needs no independence among nodes. The union over starts has probability one because the individual success probabilities tend to one. The remaining intersections use only rational intervals and integer target radii.

Every descendant measure is carried by the earlier **closed inequalities**. A zero of a density may still be a boundary point in the limiting support. The closed inequalities pass to that support and suffice for the ordinary partial-sum bound in §7. The fixed-start estimate $`e^{o(N)}`$ for the parent is essential for dimension one. A fixed exponential loss $`e^{\eta_L N}`$ alone at $`N`$ comparable to $`\log(1/r)`$ would lose a fixed power of $`r`$.

### Scope on the circle

With $`e(t)=\exp(2\pi i t)`$, $`e(t)^m=e(mt)`$ for every integer $`m`$. For $`|t-s|\le1/2`$,

```math
4|t-s|\le |e(t)-e(s)|=2|\sin(\pi(t-s))|\le2\pi |t-s|.
```

Every open ball of positive radius centered on the unit circle contains the image of a nondegenerate interval of this length or shorter, and every open arc contains the intersection of the circle with such a ball. This transfers the dimension lower bound between these formulations. The circle itself gives the upper bound one.

The probability-one event is attached to each fixed deterministic pair of sequences. When $`\sum c_n^2=\infty`$, intersecting the events for the augmented majorant and the original moduli gives the two conclusions together. One cannot choose phases after seeing the signs and retain the assertion for every value. For consecutive powers, choose the phases to cancel the signs of the augmented sequence. Dirichlet's test gives uniform convergence on a closed subarc away from 1, where the sums are therefore bounded.

### Additional assertions in the appendix

In §8 the enlarged tree counts all finite histories before a function is selected. Repeat the union over starts and the countable intersection over rational intervals with this tree. The number of nodes is $`\exp(O((\log N)^2))`$, so the same probability bound is summable. Convergence of the continuous approximants is pointwise, including on the limiting support. The obstructing indicator in §8 depends on the realized series. It excludes a simultaneous assertion for all functions of Baire class two.

In §9, the fixed compact set $`E`$ is chosen before the signs. The error probability $`4T_L/H_L^2`$ is paid once for the prefix, then the conditional scale errors are summed. The former only needs to tend to zero along the starting scales. Uniformity over all compact sets is impossible. After seeing the signs, one could use the compact support supplied by §7 for the value zero. That support has dimension one and contains no point with sum one.

For §10, the estimate on total mass needs one test per scale. Compactness gives a point satisfying all the inequalities. The endpoint errors are summable and the partial sums inside each block move by a quantity tending to zero. This suffices for ordinary convergence without specifying the limit.

## Search scope and verification

The search on 26 December 2026 covered the source papers, their citation records, the 1961 question and discussions, related literature on random Taylor and Fourier series, lacunary series and prescribed values, and the repository's issue history and branches. Further checks included arXiv, Semantic Scholar, DataCite, public proof archives and formal libraries. No earlier resolution of the general 1964 question was located in the material checked. Incomplete citation indexes, searches of only part of some sources, and unpublished work limit that conclusion.

OpenAI Codex developed the argument and conducted separate mathematical checks of the block estimates, the passage to all values and the appendix. The two statements prepared for formalization concern the explicit majorant and the sufficient condition for ordered distinct integer frequencies. In both, index $`k`$ represents term $`n=k+1`$, and convergence takes the limit of all finite initial sums. At the time of this internal review both statements had only written proofs. A later [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-random-series-convergence/README.md#external-lean-proof-of-a-mission-statement) verifies the sufficient condition for ordered distinct integer frequencies.

### Source copies

The following SHA-256 digests identify the PDFs used for the source and method comparisons.

* Dvoretzky and Erdős (1959), <https://static.renyi.hu/~p_erdos/1959-04.pdf> — `5f1472351446e0fdb961ce473cd7c07bd6e53ff3946958ff1565151f7e1c8f3a`
* Erdős (1964), <https://static.renyi.hu/~p_erdos/1964-15.pdf> — `fab55bf97696f7a4f7c947196c5221cd35d96a2489ac5d4a05dbd92968f73e2a`
* Erdős (1961), <https://static.renyi.hu/~p_erdos/1961-22.pdf> — `60860c80588580d509a7af5ca6a771a700455508359816fb861e415bbf4f5a67`
* Michelen and Sawhney, <https://arxiv.org/pdf/2509.02729> — `28e62e9714451d69e253c0acb0e3e1522599a08d26452265b2273650eadda116`
* Kakaroumpas and Soler i Gibert, <https://arxiv.org/pdf/2311.02717> — `37d0c451bf93e9fd19f85d5bed2323cd89fc12523762df2e7cf630ac331c13a3`
