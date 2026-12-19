# Second-order placement margins for balanced BEC packing

**Status:** Structural exact-threshold packing result and a relative improvement of the [spectral-interface theorem](https://github.com/1337isnot1337/solved-conjectures/blob/ee1ff147ad4fc2b21efb14895f9adf2c88b3d30e/research/bec-packing-spectral-interfaces.md). The larger margin uses the local clustering hypothesis of the [balanced two-hit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/50aeb35671bce9fe02a57ac7d70532cf0d417a3d/research/bec-exact-packing-balanced-two-hit-expansion.md). Direct written self-audit only; no independent review, Lean, priority claim, or unrestricted resolution.

## A quadratic margin

Use the balanced two-hit host conditions, including that every target of degree at least $`b/2`$ has neighborhood edge density at most one half. Write $`\gamma`$ for its local fixing parameter. The theorem still holds with raw product $`ab`$ in the interval

~~~math
n/2\le ab\le(1+c_0\gamma^2)n
~~~

for an absolute small $`c_0>0`$, and with a fixed forbidden-placement matrix satisfying both:
- all row and column sums are at most $`c_1\gamma^2n`$;
- the forbidden density is at most $`c_2\gamma^2`$ on every cut with both sides at least $`\theta\gamma^2n`$.

Here $`c_0,c_1,c_2`$ are sufficiently small absolute constants, and $`\theta`$ is sufficiently small relative to the final pointwise degree constant.

The distinction from the earlier triple-order margin is that local clustering now supplies a positive constant fraction of nonconflicting exactly-two rows for each high column. This gives column reserve $`\Omega(\gamma^2n)`$, as does global two-hit expansion for each high row. The estimates of the original fixing proof are unchanged in order when $`ab/n\le1+O(\gamma^2)`$: the hypergeometric means stay bounded, and the exactly-two lower probability on high rows stays bounded below. The local-minimum thinning and localized column influence bound remain valid.

Choose a uniform tentative map. For a specified source test of size at most d, the number of tentative forbidden placements is at most $`\varepsilon d`$ with high probability, with $`\varepsilon=\zeta\gamma^2`$ and small fixed $`\zeta`$. Indeed the subset-exposure bound on k forbidden placements is $`(c_1\gamma^2n/(n-k+1))^k`$, and use $`k=\lfloor\varepsilon d\rfloor+1`$. Choosing $`c_1`$ sufficiently smaller than $`\zeta`$ gives exponential decay in k. For inverse tests of targets use the column bound. In particular the tests work simultaneously for source and target neighborhoods of sizes bounded by a and b, respectively, using caps a or b in the thresholds, and for the whole board with threshold $`\varepsilon n`$. Tests with smaller sets than their threshold cannot fail.

Now fix by priorities and thinning, and remove any would-be fixed invalid entries. Conditional on the tentative map, the fixed-neighbor losses are no greater than the just-established invalid-entry counts. Thus they are $`O(\zeta\gamma^2a)`$ and $`O(\zeta\gamma^2b)`$, and the total loss is $`O(\zeta\gamma^2n)`$. For high rows the retained neighbor image sets still have size at least $`\gamma a/4`$, more than the prescribed two-hit set size. Enlarging U cannot spoil the retained double hits. For high columns each lost contributing fix erases at most a repeat indicators, for a total of $`O(\zeta\gamma^2ab)=O(\zeta\gamma^2n)`$; returning fixed rows to the unfixed set only adds to the statistic. The baseline increase from the product bound is at most $`c_0\gamma^2n`$ and the placement board costs a further $`c_1\gamma^2 n`$ pointwise. Thus minimum degree stays a positive constant times $`\gamma^2n`$.

On cuts of the stated size, the enlarged raw product costs at most $`O(c_0\gamma^2|S||T|)`$, loss from the board costs at most $`c_2\gamma^2|S||T|`$, and the fixed-neighbor image sets retain the required two-hit witnesses. Taking the constants small keeps positive cut density of order $`\gamma^2`$. The board also contains all retained fixed placements. These are the hypotheses of the existing [Kim–Liu rotation lemma](https://arxiv.org/html/2612.10346v1), so it completes the packing. This quantitative version does not replace the stronger assumption-free local-clustering result when the target neighborhoods may be near cliques.

## Quadratic-scale interfaces

As in the spectral-interface theorem, take two locally expanding target blocks and the near-proportional source caps supplied by a random partition. Assume each induced target block has the preceding local clustering bound and the two-hit conditions. For the between-block matrix $`K=pJ+E`$ of the second block, a sufficient set of inequalities is

~~~math
at\le c_1\gamma^2n_{\rm block},\qquad
ap\le(c_2/2)\gamma^2,\qquad
a\|E\|\le(c_2\theta/2)\gamma^4n_{\rm block}.
~~~

Here a is the global source cap, t is the maximum interface degree, and the constants can be made smaller if the two blocks use different local scales. The forbidden new-board matrix is bounded entrywise by $`B P K`$, where B is the source adjacency to the earlier packed class and P records its bijection. Since $`\|B\|\le a`$, the error density on the required cuts is at most $`a\|E\|/(\theta\gamma^2 n_{\rm block})`$. The singleton bound follows from at. Sequential packing therefore works as in the earlier theorem.

For two equal blocks at balanced exact degree product, take a regular bipartite circulant interface of degree t equal to a sufficiently small constant times $`b\gamma^2`$. As previously, it can have nonconstant singular values $`O(\sqrt{t\log n})`$ by sampling distinct offsets and applying Fourier concentration. The spectral condition follows because $`b`$ grows as $`\sqrt n`$. Prepare expanding interiors with actual degree cap $`b-t`$ using the binomial realization, so the full target has actual cap b. Their local clustering densities tend to zero, and the two-hit lower bounds retain fixed relative slack. An a-regular source gives exact global equality. The interface grows at order $`b/\log^2 n`$, rather than $`b/\log^3 n`$ in the no-clustering theorem.

## Audit and attribution

The rotation is due to Kim and Liu. This note uses the positive quadratic row and column reserves from the balanced theorem to absorb both a product error and larger static placement costs. Checked the invalid exposure at the quadratic scale, the simultaneous lower-degree and cut reserves, the pointwise-versus-spectral budgets, and the exact actual-degree realization. No independent review or unrestricted resolution is claimed.
