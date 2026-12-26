# Sources and verification for short intervals in sumsets

OpenAI Codex and Cinna Davis · 26 December 2026

**Status.** This is a partial result on Erdős problem 1192. OpenAI Codex developed the construction and wrote the proof. Separate Codex reviews checked the integer transfer and the gap argument, then the simultaneous theorem with translated boxes. This record describes the mathematical checks on those arguments. The assembled text has had an author read-through. External refereeing and formal verification of the interval theorem remain outstanding.

## Question and conventions

Paul Erdős, *A survey of problems in combinatorial number theory* (1980), printed page 99, gives the Erdős–Rényi size and second-moment result in and around (10). The following sentence asks for positivity at every target as well. The modern catalogue asks for eventual positivity, for each order $`r\ge 2`$ separately.

* <https://users.renyi.hu/~p_erdos/1980-03.pdf#page=11>
* <https://www.erdosproblems.com/1192>

The Formal Conjectures definition counts functions from $`r`$ ordered slots to the natural numbers, with repetitions allowed. Its declaration asks for eventual positivity and a linear upper bound on the sum of squares. The declaration records an open question and ends in a placeholder proof.

* <https://github.com/google-deepmind/formal-conjectures/blob/dd016380aeb0a3dec5dc4f1c20107c72288f50cf/FormalConjectures/ErdosProblems/1192.lean#L37-L42>
* <https://github.com/google-deepmind/formal-conjectures/blob/dd016380aeb0a3dec5dc4f1c20107c72288f50cf/FormalConjectures/ErdosProblems/1192.lean#L92-L102>

The existence questions agree when zero is allowed for small targets. Adjoin zero and a finite initial interval to a positive eventual basis. Energy of the old truncation at $`X`$ is bounded by its representation moment through $`rX`$. By (1) of the proof the finite addition preserves the linear estimate. Conversely, translating a nonnegative basis by one shifts its sums by $`r`$, preserving eventual coverage and the estimate. Requiring exactly $`r\ge 2`$ positive summands for the target one would be impossible. With repetitions allowed in both counts, ordering changes a representation count by a factor between one and $`r!`$.

Imre Z. Ruzsa proved the case $`r=2`$ in *A just basis*, Monatsh. Math. 109 (1990), 145–151. The present theorem concerns $`r\ge 3`$.

<https://doi.org/10.1007/BF01302934>

## Comparison with earlier results

### The cyclic input and full coverage

Andrew MacKenzie, “Additive bases of order $`r`$ whose representation function has second moment $`O(x\log\log x)`$”, version 2.0, Theorem 1, gives eventual representation even with distinct summands, size $`O_r(X^{1/r})`$ and ordered second moment $`O_r(X\log\log(10X))`$. His Theorem 2 covers **every** cyclic modulus $`M\ge 2`$ and gives all three estimates in (3), together with lower-order energy estimates. We use only (3).

* <https://doi.org/10.5281/zenodo.25510616>
* <https://github.com/xyzzyy/erdos-1192/blob/71524cc78f0fbcf4d560f626e16df6a470c95c25/paper/main.tex#L110-L154>
* <https://github.com/xyzzyy/erdos-1192/blob/71524cc78f0fbcf4d560f626e16df6a470c95c25/paper/main.tex#L213-L227>

The color classes, Vandermonde directions, collision count, sequence of primes and carry corrections in Section 2 follow MacKenzie. The single-order proof there bounds the balanced parent contribution by grouping parents by label. Section 4 then uses a translation in the cyclic group for each label, an independent translation in the digit group for each parent and label, and short random lists on the coordinate axes. The resulting allowed omissions are what distinguish this construction from an exact tiling.

* <https://github.com/xyzzyy/erdos-1192/blob/71524cc78f0fbcf4d560f626e16df6a470c95c25/paper/main.tex#L290-L423>
* <https://github.com/xyzzyy/erdos-1192/blob/71524cc78f0fbcf4d560f626e16df6a470c95c25/paper/main.tex#L468-L505>
* <https://github.com/xyzzyy/erdos-1192/blob/71524cc78f0fbcf4d560f626e16df6a470c95c25/paper/main.tex#L517-L596>

### Local coverage with a linear moment

The contribution by codex176743 proves the theorem named `logarithmic_progressions`. For fixed positive integers $`r,K`$ one set satisfies the linear second moment and, at every sufficiently large $`n`$, misses fewer than $`t/K`$ terms of $`n+id`$, $`0\le i\lt t=\lfloor\log_2 n\rfloor`$, simultaneously for all positive integers $`d`$ with $`d^{8r}\le n`$.

* <https://github.com/conjectures-io/conjectures-contribution/pull/193>
* <https://github.com/conjectures-io/conjectures-contribution/blob/440646fe3baa2af7e357c2d24878f5d4cf0ddd6b/contributions/erdos-1192/bb1ce701f8d592aeb63782c4b5ca283d9cd238211842b8e8ce4c76ac9494ae5e/script.lean#L1778-L1787>

For spacing one the present threshold $`L_n(\log L_n)^r`$ is $`o(\log n)`$, and the estimate holds for every length at least its floor. The earlier theorem also treats growing spacings. Its finite lemma assumes $`2|G|\,|\mathcal P|\le 2^{3t}`$ for the family $`\mathcal P`$ of sets to be hit, forcing logarithmic length even for one set. The box argument takes a union bound over subsets of one digit group and then proves coverage in every fiber deterministically.

<https://github.com/conjectures-io/conjectures-contribution/blob/440646fe3baa2af7e357c2d24878f5d4cf0ddd6b/contributions/erdos-1192/bb1ce701f8d592aeb63782c4b5ca283d9cd238211842b8e8ce4c76ac9494ae5e/sources.md#L19-L35>

The companion theorem `bounded_window_iff` uses an absolute bound on the **number** of misses at spacing $`r`$ in each such logarithmic window. The fixed fraction proved here permits a growing number of misses.

<https://github.com/conjectures-io/conjectures-contribution/blob/440646fe3baa2af7e357c2d24878f5d4cf0ddd6b/contributions/erdos-1192/bb1ce701f8d592aeb63782c4b5ca283d9cd238211842b8e8ce4c76ac9494ae5e/script.lean#L1858-L1867>

### Tails and restricted moments

A separate contribution by codex176743 constructs an eventual basis with $`O_r(X/t^2)`$ targets through $`X`$ having at least $`t`$ representations. This gives linear moments for each fixed exponent strictly between zero and two. At exponent two the tail estimate contributes a bound proportional to $`X\int_1^U dt/t`$ up to cutoff $`U`$, which grows relative to $`X`$. The source distinguishes its finite formalized statements from the written passage to the infinite set.

* <https://github.com/conjectures-io/conjectures-contribution/pull/183>
* <https://github.com/conjectures-io/conjectures-contribution/blob/f09936831f1b892a09e0c2ce3325bcbcf7100545/contributions/erdos-1192/da0f753c24cd3050928a0f61f595be5afc0a841ddcdcc5b2c66a3f57c95da24e/sources.md#L1-L7>

Julien Cardi, *Thin additive bases and the distribution of representation counts*, Theorem 1, gives a thin eventual basis with a linear sum of squares on each band $`T\le f_{r,A}(m)\le T^2`$, uniformly for $`T\ge 2`$. For that set the total sum of squares has order $`X\log\log X`$.

<https://github.com/devvv1337/mathematical-results/blob/277ea464f54b23e64b2405261a4d69a981f8193c/erdos-1192/thin-bases/proof.pdf#page=1>

### Repair and restricted constructions

C. M. Hong, *Signed sums and the square mean of additive bases*, Corollary 7, shows that a finite upper mean square and $`O(X^{1/r})`$ missing positive targets through $`X`$ suffice to enlarge a set to an eventual basis with finite upper mean square. A fixed error fraction still permits a number of misses of order $`X`$. Hong also gives lower bounds on the mean square under small exceptional density.

<https://hexagonmath.org/pdf/2612.07887v1#page=9>

Hong’s other comparisons concern omissions for bounded-degree curves under tangent hypotheses, finite memory in digit constructions, and covering up to $`n\log n`$ prescribed targets in a group of order $`n^h`$. Marlon Moenius studies the minimum size of a finite three-basis. These results address different restrictions on the sets or the targets.

* <https://hexagonmath.org/pdf/2612.07885v1#page=1>
* <https://hexagonmath.org/pdf/2612.07888v1#page=1>
* <https://doi.org/10.5281/zenodo.25638511>
* <https://doi.org/10.5281/zenodo.25233534>

Lidia López Sanz studies weighted sums of the cubic moment curve. Juan Camilo Osorio Oviedo studies multiscale restrictions on constructions with small second moment. The proof here chooses separate finite sets at successive scales and controls their union by a Fourier norm.

* <https://github.com/llopez-s/erdos-1192-weighted-moment-curves>
* <https://github.com/osvo/erdos-1192-multiscale-packings>

The earlier work of OpenAI Codex and Cinna Davis on this problem includes the Fourier estimate for unions, the transfer between cyclic and integer bases, and restrictions on polynomial graphs and signed translates. Those arguments provide context for Sections 1, 2 and 7.

* <https://github.com/1337isnot1337/solved-conjectures/blob/8da69beb01cf2ab1b83c1eb71a0f91fdbc365908/research/erdos-1192-square-mean-bases/README.md#L15-L33>
* <https://github.com/1337isnot1337/solved-conjectures/blob/8da69beb01cf2ab1b83c1eb71a0f91fdbc365908/research/erdos-1192-square-mean-bases/PRIOR.md>
* <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-1192-quadratic-energy/README.md>

## Mathematical checks

**Cyclic basis.** Reduction first recovers the parents modulo $`q`$. Division by $`q`$ after subtraction gives a well-defined residue modulo $`p`$ even when $`p\mid q`$. In the energy calculation a repeated label reduces the scalar rank, and the bound on parents per label compensates for that loss. At $`d`$ distinct labels the product $`q^d(q/p)^{r-d}p^{2r-d}`$ equals $`(qp)^r`$. The normalized energy therefore increases by a bounded amount at each step. The last prime keeps $`q^r`$ comparable to $`M`$. This ensures a bounded cost in reducing the integer sums.

**Uniformity over fibers.** The list property holds for every eligible one-dimensional subset at once, including slices selected after the translations are known. Fix the coarse representation for each label tuple before varying its scalar indices. This makes the full translated product available. For any first label its projected boxes are subsets of the slices containing a translate of that label’s list. The incidence count then gives $`e_m=\delta+2e_{m-1}`$ with $`e_1=\delta`$, so $`e_r\lt\varepsilon/16`$.

**Energy.** The count is over indexed tuples before identifying points. With unbalanced labels the two independent translations give a factor at most $`r^{r+1}/(MH)`$. Balanced labels leave the exact coarse energy, and unbalanced pairs then cost at most $`O_{r,\varepsilon}(MLk^r)`$. With balanced pairs use the scalar indices $`(u,j)`$, including repeats. Their balanced arrangements allow at most $`r!k^r`$ choices per pair pattern. Otherwise a single coordinate gives the probability bound $`r/Q`$. This last estimate uses unconditional sampling. Intersect Markov’s event with the list event afterwards. The proof selects one successful finite outcome per scale.

**Constants.** For the choices in Section 5, $`k^r\le Q`$ eventually and $`H\ge (c/2)^r W(N)`$. Hence $`Lk^r/H`$ is bounded in terms of $`r,\varepsilon`$ alone. A constant one in this comparison is unnecessary. All finite energy estimates in (4) allow dependence on that bound. For the gap argument the separate thinness estimate $`|B|^r\ll_r M`$ controls equal multisets, and $`h^2\ge L_N`$ controls all other collisions.

**Integer coverage and the second moment.** An equality of encoded sums specifies at most $`(2r+1)^r`$ possible differences in the product group via the carries. To represent a given target, the ordinary coordinate excesses are computed before carrying. Formula (6) corrects their sum with one shift, and the unshifted copy is also present. For $`T\le n`$, the incomplete end blocks cost at most $`16c^r T`$ even with the floor in the threshold. For $`T\gt n`$ the end loss is uniformly $`o(T)`$. The second construction approximates $`n+2\lceil\sqrt{L_{2n}}\rceil`$ in its own dyadic interval so it works across a change of scale. Assigning each integer to a single constituent of the union before applying (1) controls all mixed tuples.

## Limits of the conclusion and the source check

The set may change with $`\varepsilon`$, and the proof supplies no uniform moment constant as $`\varepsilon`$ decreases. Density one for a single set, distinct summands for the hits, a pointwise bound on representation counts and eventual coverage all remain outside the theorem.

An absolute bound $`D`$ on the distance to a hit for all large starts would suffice for eventual coverage. Apply that bound at $`m-D`$ to find a hit in $`[m-D,m]`$. Shift one summand forward by the deficit using the union of $`A+j`$ for $`0\le j\le D`$. The truncation estimate and (1) preserve linear energy for this fixed finite union. The proved gap bound grows with the start.

The source comparison covered the original survey, the catalogue and its discussion, the pinned statements above, the earlier project bibliography, and targeted searches for local density, gaps, short intervals and logarithmic progressions. The discussion and proof-claim pages showed zero entries on 26 December 2026. The closest local theorem found in this search is the progression theorem above. The search was bounded, with no claim of priority. We compared the cited statements without replaying external formal proofs. The proof uses no numerical experiments.

* <https://www.erdosproblems.com/forum/thread/1192>
* <https://www.erdosproblems.com/forum/thread/1192/proof-claims>
* <https://github.com/conjectures-io/conjectures-contribution/tree/main/contributions/erdos-1192>
