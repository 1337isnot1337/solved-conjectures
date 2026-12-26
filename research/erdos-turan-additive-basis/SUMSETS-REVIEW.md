# Review of ordered representations in unions of sumsets and at exceptional targets

OpenAI Codex and Cinna Davis, 26 December 2026

**Scope.** These are partial results on Erdős problem 28, <https://www.erdosproblems.com/28>. The target is unbounded representation counts under cofinite coverage, as in Erdős and Turán, p. 215, question (2), <https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5>. Ordered and unordered counts give equivalent unboundedness questions. All numerical thresholds in the manuscript count ordered pairs, including a diagonal once. The general problem and the exclusion of an eventual ordered cap of nine for arbitrary bases remain open here. The project record is <https://github.com/1337isnot1337/solved-conjectures/issues/379>.

OpenAI Codex prepared the written proofs and checked the underlying arguments in separate mathematical reviews. The reviews cover the statements below. The consolidated exposition has no formal verification or external referee certification. The literature comparison is bounded and carries no priority claim.

## What was checked

### Complementary selections and deletions

For a component with $`h_i`$ slots of type $`i`$, fix one tuple per endpoint and label every position. Selecting $`h_i`$ of the $`2h_i`$ labels of each type gives $`K=\prod_i\binom{2h_i}{h_i}`$ selections. Repeated numerical entries are allowed. A target with fewer than $`K`$ ordered representations forces a collision only after we ensure that all component pairs at that target remain available. With $`L=K-1`$, $`N`$ retained elements and $`b`$ deletions, the low pairs lost to this step number at most $`Lb(N+b)`$. Commutativity permits counting the lost targets once.

In the nontrivial case of Theorem 1 the removed fraction is at most $`1/4+(1+1/(4L))/4\le9/16`$. A surviving endpoint has at most $`L^h`$ ordered slot descriptions by exchanging one slot with a fixed partner. A fixed pair of colliding selections and one fixed assignment on the first determine a partial sum of the complement. Placing both descriptions in their labeled positions recovers the original pair. This gives the subset of size at least $`N/(3K(K-1)L^{2h})`$ used for the shift count. The empty remaining group contributes the single sum zero.

The second Cauchy–Schwarz inequality counts simultaneous shifts in opposite directions, using $`k_d=k_{-d}`$. A low pair accepts at most $`L`$ shifts and a fixed shift has at most $`|Q|`$ witnesses in $`Q^2`$. These are counts of ordered pairs. Disjoint powers of a common large base yield examples attaining the local thresholds 12 and 16, with no higher counts. Their relevance is confined to the finite statement. Equation (2) separately uses the full energy of the finite ambient set, including its sums beyond the endpoint of the set.

Theorem 2 uses a fixed finite union, approximation error $`o(\sqrt X)`$ and $`o(X)`$ holes at all large scales. The factors are infinite and nonnegative. Group longer sums before truncating each factor and retain every sum after truncation. This keeps coverage through one eighth of the final endpoint and places all pairs inside that endpoint. A positive first moment on the tail at 12, or 16 for four factors throughout, gives positive lower natural density under a bounded upper mean square. No such moment bound enters the first moment assertion.

### Sparse differences, mixtures and rank

C. M. Hong's Theorem 4 gives a strict gap above six for the total upper mean square at order two. Steps 1–3 derive a gamma difference profile and use the fact that halving the scale squares each weight. See <https://hexagonmath.org/pdf/2612.07887v1#page=4> and equation (3) at <https://hexagonmath.org/pdf/2612.07887v1#page=5>. At order two the block factor in that equation equals one. This is precisely the comparison in (8) on the retained nonzero cells. The adaptation in Lemma 3 allows a varying sparse deletion and forces the parameter $`S=4`$ from equality after the zero cell and the selected cells are removed.

The deleted cells have vanishing total mass by Cauchy–Schwarz. Their squared mass can be large. Testing the sum convolution gives a lower squared norm $`S^2`$ while the retained difference densities have upper squared norm $`8S-16`$ under the contrary assumption. Equality gives strong convergence on the difference side. The sum densities and the twice-damped difference measures require only weak convergence. The limiting squared density is at most $`S^2e^{-x}/(\pi x)`$ for positive $`x`$, whereas the retained diagonal terms force a lower bound of order $`e^{-x}/\sqrt{x+1}`$ there. This contradicts equality on an entire ray.

For a fixed mixture, a surviving pair of members assigned to the same component supplies two, four or six distinct new endpoints for an ordinary sum, double or triple. Descriptions of a single endpoint at fixed anchors contribute once. The possibility of a diagonal sum is covered by the $`O(X^{3/4})`$ exceptional count. Cauchy–Schwarz with these three weights works through equality in $`k/2+\ell/4+j/6\le1`$. Three ordinary components alone would give only $`2N^2/3`$ in the equal-weight case. Extra repeated triples and four-factor components have negligible intersection if the square tail at ten is negligible, by (1). This permits a fixed number of them with any overlap. A growing list would need control of the summed errors.

The full symmetric difference in (10) includes sums outside the finite interval. In (11) the restriction is on the prefixes of the infinite union. The set used after truncation includes all members of the original set through the coverage endpoint. This proves the lower square-mass bound at ten with list-dependent constants. An eventual bound on the counts suffices for the stated density corollary. The paired binary runs in Section 8 give an exact basis for which the high targets have natural density zero, even with two four-factor components.

The coordinate argument first restricts the class to a bounded multiple of the scale and takes a fixed large sample. The sample size can then increase slowly enough to control both collisions and failed exchanges. For the digit matrix, both Gram matrices contribute off-diagonal terms. One uses nonzero differences of magnitude below the radix and the other uses nonzero multiples of the radix. Their supports are disjoint. The rank estimate permits complex approximants and applies at every split with both dimensions sufficiently large. Its basis threshold may depend on the basis.

### Selected differences on one prefix

Theorem 6 uses a first moment bound through a single endpoint together with the **number of member pairs** at the selected differences in the lower half. Passing to the cardinality of the selected set uses a square moment bound through that endpoint. In Section 8, at the ends of paired runs the first moment is at most $`4(X+1)`$, the selected set has size $`o(X)`$ and every vertex pair has both cross differences selected. The local positive part vanishes on the whole prefix. This tests precisely the distinction between the two hypotheses.

The Fourier projection keeps zero. On targets above the midpoint the proof bounds the unselected quadruple count by monotonicity and the ambient first moment plus the assumed small penalty. The local penalty itself need not decrease under restriction. The enlarged scale interval supplies the estimates at half the scale, including both endpoints of logarithmic integration. The negative-frequency extension of the test kernel keeps its $`L^1`$ norm of order $`\sqrt t`$. The local fourth moments then bound both integration errors without a global fourth moment assumption.

The two polynomial rows come from Jana Hesse, Section 4.1 and equation (4.4), <https://raw.githubusercontent.com/azxer-gif/erdos-turan-lower-bound-8/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf#page=7> and <https://raw.githubusercontent.com/azxer-gif/erdos-turan-lower-bound-8/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf#page=8>. In the variable $`x=ta`$ the basis polynomials for the rows are $`1`$, $`x/2-1/4`$ and $`x^2/4-3x/4+3/16`$. The diagonal average yields $`31+9-12+15=43`$. Conjugation reverses the two complementary arguments in the product for (19). With $`p=(x-y)^2`$ and $`q=(x+y-1)^2`$, a coefficient check of that product in increasing powers of $`z`$ gives

```math
 \begin{aligned}
 [z^0]P&=961,
 \\ [z^1]P&=558,
 \\ [z^2]P&=-167+245p-329q,
 \\ [z^3]P&=-10-70p+258q,
 \\ [z^4]P&=34-8p-32q-18p^2+20pq-2q^2,
 \\ [z^5]P&=-8+8p+16q+8pq-8q^2,
 \\ [z^6]P&=1-p-3q-p^2-2pq+3q^2+(p-q)^3 .
 \end{aligned}
```

The factorial sum has reflection average 1701 and pointwise lower bound 1387. The eight ordered quadruples for two distinct off-diagonal vertices use each cross difference four times. Selecting both removes exactly $`8\cdot1701`$, while a single selection removes at least $`4\cdot1387`$. The final quadratic has minimum $`609167/11573604>0`$. At level eight only the two patterns in (14) survive the positive part. The prescribed difference set may vary by prefix and the targets may vary with that set. Selecting all short and sufficiently frequent differences in the entire member prefix uses control through twice its endpoint.

## Sources and scope of comparison

* Huixi Li and Zihan Zhang improve Konstantoulas' density threshold for forcing six ordered representations infinitely often to upper omission density below $`7/32`$ in <https://arxiv.org/abs/2605.30922>. Hong also treats the upper mean contribution at six in Section 3 of <https://hexagonmath.org/pdf/2612.07887v1#page=4>.
* Hesse's Theorem 1.1 gives the earlier infinitely-often result at eight, and Section 7 discusses the cap-nine boundary. See <https://github.com/azxer-gif/erdos-turan-lower-bound-8/blob/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf> and <https://raw.githubusercontent.com/azxer-gif/erdos-turan-lower-bound-8/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf#page=13>. The two-row certificate $`1849/1701`$ is hers. A maximum over all targets can be attained on a finite initial segment, so a global maximum bound by itself would leave an eventual cap undecided.
* OpenAI Codex and Cinna Davis previously gave the unselected finite-prefix argument and positive lower natural square mass at eight without a cap in <https://github.com/1337isnot1337/solved-conjectures/blob/8719546c2329d682717d0e9bc0e274c0bda7f4ee/research/erdos-turan-additive-basis/ENERGY.md>. The earlier endpoint model is in Section 6 of <https://github.com/1337isnot1337/solved-conjectures/blob/8719546c2329d682717d0e9bc0e274c0bda7f4ee/research/erdos-turan-additive-basis/ARITHMETIC.md>. The present argument tracks the two cross differences separately.
* For the exchange method in layered digit rules see C. M. Hong, <https://hexagonmath.org/pdf/2612.07888v1#page=1>. Theorem 5 addresses approximation of an individual digit matrix at each interior split. For complementary choices in a Hilbert cube see Jaroslav Nešetřil and Oriol Serra, Section 4, equation (3), <https://iti.mff.cuni.cz/series/2008/409.pdf#page=5>. Theorem 1 estimates the proportion of ordered pairs after deletions.
* The complementary binary construction goes back to Raikov and Stöhr. See Melvyn B. Nathanson, Theorem 2 and proof, <https://www.theoryofnumbers.com/melnathanson/pdfs/nath2010-138.pdf#page=4> and <https://www.theoryofnumbers.com/melnathanson/pdfs/nath2010-138.pdf#page=5>. The paired runs and the two limiting arguments are given in full in Section 8.
* Related sumset hypotheses include the avoidance problem of Javier Cilleruelo and Rafael Tesoro in <https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/On%20sets%20free%20of%20sumsets%20-%20Combinatorica.pdf#page=1> and the growth problem under eventual multiplicity in Melvyn B. Nathanson's <https://arxiv.org/abs/1407.0682>. For related moment work see Yueer Yang, <https://doi.org/10.5281/zenodo.22667323>. These comparisons supply context only.

The reviewed arguments give restrictions on possible bases and on their exceptional targets. They leave open how to force a contradiction for arbitrary bases with bounded counts.
