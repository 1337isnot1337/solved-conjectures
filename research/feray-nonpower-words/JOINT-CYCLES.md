# Joint cycle limits for words in random permutations

Fix any finite list of nonidentity elements of a free group of finite rank. Substitute the **same** tuple of independent uniform permutations of $`[n]`$ into every word. Write $`X_n(w)`$ for the decreasing list of cycle lengths of the resulting permutation, divided by $`n`$ and padded by zeros.

**Theorem.** The vectors $`X_n(w)`$ converge jointly in distribution in the sum norm. The following rule gives the limit, including all dependence between the words.

1. Cyclically reduce each word and write its circular string as a power of a shortest block. Identify blocks that differ by rotation or by inversion and rotation. Take one representative $`u_j`$ of each class. Each original word is conjugate to some $`u_j^{\pm d}`$ with $`d\ge 1`$.
2. Independently for each class, sample a Poisson–Dirichlet partition of parameter one, denoted $`\mathrm{PD}(1)`$. This is the decreasing rearrangement of the pieces obtained by breaking off independent uniform fractions of a unit stick. Give its parts independent uniform residues modulo any common multiple $`m`$ of the exponents $`d`$, independently of the masses.
3. For a word with root class $`j`$ and exponent $`d`$, use that class's **same** marked partition. Replace each part of mass $`x`$ and residue $`a`$ by $`g=\gcd(a,d)`$ equal parts of mass $`x/g`$, then sort. In particular $`\gcd(0,d)=d`$.

For each single word the normalized length seen from label 1 converges to a size-biased pick from its output partition. Equivalently it has the law of $`U/\gcd(A,d)`$ for independent $`U`$ uniform on the unit interval and $`A`$ uniform modulo $`d`$. A non-power therefore has both of Féray's limits even with inverse letters and arbitrarily many generators.

There is also separation from the small cycles. Let $`C_n`$ collect all cycle counts up to any fixed length in the given list. For every bounded continuous test $`f`$ of the joint ranked vectors $`X_n`$,

```math
\sup_B \left|\mathbb E[f(X_n)\mathbf 1_{\{C_n\in B\}}]
-\mathbb E[f(X_n)]\,\mathbb P(C_n\in B)\right|\longrightarrow 0 .
```

For instance, the limits for $`u`$ and $`u^2`$ share a partition. The square splits precisely the even-tagged parts in half. Words $`u,v`$ with distinct root classes have independent limiting partitions, even if the same generators occur many times in both.

This is a written supplement to the [positive-word theorem](PROOF.md). Féray mentions inverse letters in [Problem 5](https://ems.press/content/serial-article-files/53596?nt=1#page=66) and sets them aside. The joint and power statements here are extensions. See the [scope and audit](JOINT-AUDIT.md). Lean verifies the original positive two-letter theorem. The [Lean progress report](JOINT-LEAN.md) covers the joint unmarked limit, uniform separation from short counts of fixed powers, a conditional residue comparison, the marked transition limit and stationarity of subsequential limits on finite marked samples.

## 1. A joint law for the phases

Only the representatives need to be analyzed. Treat each as a circuit in order of application. Reversing the display order of every word preserves powers and the equivalence of root classes. A phase is a position just before one of its letters, indexed modulo the circuit length. Within each circuit of length $`L`$, let $`P_0=1`$, $`P_{i+1}=g_{a_i}^{\epsilon_i}P_i`$, where $`\epsilon_i\in\{1,-1\}`$, and put $`W=P_L`$. Suppress the circuit index when working in one circuit.

Choose a finite palette on each circuit, a permutation $`R`$ of that palette and an integer $`B`$. Allow every coloring $`c`$ of the labels satisfying

```math
c(Wx)=R c(x)
```

except at most $`B`$ labels. Choices can depend on all the input permutations. Put $`c_i(x)=c(P_i^{-1}x)`$ and take one uniform label $`x`$ for **all** phases on all circuits.

**Phase lemma.** Conditional on the permutations, the law of this entire row of colors approaches the product of its marginals in total variation, in probability, uniformly over the allowed colorings. Each marginal is its circuit's empirical color law.

### Entropy of the twofold cover

Orient every occurrence of generator $`a`$ in the direction of the map $`g_a`$, reversing the circuit edge when the letter is negative. For each generator make two lists of phases, its sources and its targets, in corresponding occurrence order. Call their names $`+a`$ and $`-a`$. At phase $`i`$ the two names are the next signed letter and the inverse of the previous signed letter. They are distinct by cyclic reduction. Thus no phase repeats in a list and every phase is in exactly two lists. This includes one-letter circuits, whose phase belongs to both lists for that generator.

The target projection of the row at $`g_a x`$ is a fixed coordinatewise bijection of the source projection at $`x`$, off a bounded number of labels. Away from a wrap it is the identity. On the last edge it applies $`R`$ for a positive letter or $`R^{-1}`$ for a negative one. Indeed $`c_L(x)=c(W^{-1}x)=R^{-1}c_0(x)`$ off at most $`B`$ labels. In particular the two projected empirical laws agree up to this bijection and an error of order $`1/n`$.

Let $`p`$ be a possible row type and $`p_S`$ the projection to a list $`S`$. As in [the multinomial count](PROOF.md#1-colors-at-different-phases), there are at most $`\exp(nH(p))`$ arrays of that type. For each fixed array and generator, its target rows in random order are uniform on a multiset orbit of size $`\exp(nH(p_{-a})+O(\log(n+1)))`$. Only polynomially many orders match the prescribed rows off boundedly many sites. Multiplying over independent generators and summing over polynomially many types excludes any fixed positive gap between the sum of target entropies and $`H(p)`$, with probability tending to one.

In a limiting type the paired projections agree after their bijections. Thus the sum of target entropies equals half the sum over all lists. The latter half-sum is at least $`H(p)`$. Indeed expand each entropy by the chain rule in any one coordinate order. Each coordinate occurs twice and each time conditions on a subset of all earlier coordinates. Hence all surviving limits have equality.

### Why equality separates the circuits

Equality makes the coordinates in each list $`S`$ independent of its complement. Put the complement first in the chain rule. The nonnegative differences contributed just by the list $`S`$ sum to $`H(p_S)-H(S\mid S^c)`$, which must vanish. Here conditional entropy refers to the indicated subvectors. Factorizations over partitions persist under common refinement, by marginalizing one factorization to each block of the other and multiplying. Consequently the row factors over classes of phases with the same two names.

Refine these classes repeatedly. For each of the two names at a phase, record the current class of the neighbor reached along that name. Split a class whenever these records differ. The law still factors. In fact the projection to one list factors over its current classes. Carry the factorization of the opposite list back by the edge pairing and coordinatewise bijections. This splits the first list by neighbor class. Each old class meeting the first list lies entirely in it, so marginalization gives the asserted refinement within every old class. Apply this to all lists.

The finite refinement stabilizes. Two phases still together read the same infinite signed string when one starts along the same name and always proceeds without backtracking. At each next phase the incoming edge has the opposite name and there is exactly one other choice. The two periodic strings have the same least period, the length of their non-power blocks. Thus they come from the same representative, possibly in opposite directions. No nonempty cyclically reduced word equals a rotation of its inverse. Such a reflection of the circular string either fixes a letter, making it self-inverse, or pairs two adjacent letters as inverses. In the same direction distinct phases would give a shorter period. Hence every final class is a singleton.

This proves product structure for every surviving limit. More explicitly, compactness of the finite simplex and continuity of entropy give a positive lower bound on the target entropy gap for types at any fixed positive distance from product once the pairing errors are small enough. Otherwise a convergent subsequence would contradict the equality argument. The counting bound therefore proves the stated uniform assertion.

## 2. Switches and the unmarked law

Choose a generator $`a`$, take independent uniform labels $`s,t`$ with replacement and put $`T=(s\,t)`$, with the identity used at coincidence. Replace $`g_a`$ by $`g_a T`$. This preserves the joint input law. In a circuit the new word permutation is
```math
W'=W T_r\cdots T_1,\qquad T_h=P_{q_h}^{-1}T P_{q_h}.
```
Here the occurrences are in application order. For an occurrence at $`i`$ take $`q_h=i`$ for a positive letter and $`q_h=i+1`$ for a negative letter, using the actual $`P_L`$ at a negative wrap. Indeed a positive occurrence inserts the switch before the step and a negative one inserts it after the step, since $`(g_a T)^{-1}=Tg_a^{-1}`$. Carrying the cumulative right factor through the next step gives the displayed formula, even for repeated endpoints.

First forget residues. Color each circuit by the arcs and bins of [the simultaneous cut argument](PROOF.md#2-simultaneous-cuts), with mesh $`b=\lfloor\delta n\rfloor`$ and identity $`R`$. A long cycle is cut into arcs of size at most $`b`$ and short cycles are packed whole in bins of size at most $`2b`$. For fixed $`\delta>0`$ the palette and number of boundary errors are bounded. The sources of all occurrences of $`a`$ are distinct phases, including across circuits. The phase lemma for $`s,t`$ and the bounded wrap errors therefore couple **all** endpoint colors to those of independent uniform endpoints, with failure probability tending to zero. For the negative wrap use $`c_L`$ as in Section 1. After matching colors sample the labels conditionally in each model. The independent switches are independent across circuits conditional on the original inputs.

In any one circuit the chance of a repeated bin or arc in the independent model is at most $`2\delta\binom{2r}{2}`$. Off these errors, marks have the same circular successors in the two models. After the switches their successors are composed with the same matching of marks. Thus cycle-count changes agree exactly, and normalized ranked outputs differ by at most $`4r\delta`$ in sup norm, as in the linked argument. In particular the possible count error on the exceptional event is bounded by $`2r`$. The number of circuits is fixed. Send $`n`$ to infinity first, then $`\delta`$ to zero.

Write $`K`$ for the [split–merge kernel](PROOF.md#3-the-limiting-kernel-and-a-second-stationarity-identity) on decreasing subpartitions of mass at most one. Two independent mass picks in distinct parts merge them. Two picks in the same part split it at a uniform fraction. A miss gives a holding step. For any one circuit choose a generator occurring $`r>0`$ times. By the discrete kernel approximation and cycle-count drift in [Section 3 of the original proof](PROOF.md#3-the-limiting-kernel-and-a-second-stationarity-identity), every subsequential marginal limit $`\nu`$ satisfies
```math
\nu K^r=\nu,\qquad
\sum_{h=0}^{r-1}\nu K^h D=0,\qquad D(x)=2\sum_i x_i^2-1.
```
Only the switch comparison and invariance of the input law were needed to obtain these equations. The [mass argument](PROOF.md#4-no-mass-is-lost) and [removal of the phase average](PROOF.md#5-removing-the-phase-average) now apply without change. Each marginal is $`\rho=\mathrm{PD}(1)`$ and has mass one. In particular all marginal sequences are tight in sum norm, since coordinate convergence to a partition of mass one implies sum-norm convergence. Finite families are jointly tight.

For clarity, the unmarked product also follows directly from these switches. If $`r_{ja}`$ counts occurrences of $`a`$ in circuit $`j`$, each joint limit is stationary under $`\bigotimes_j K^{r_{ja}}`$ for each $`a`$. This follows first on products of continuous functions on the compact subpartition space by the coupling and uniform discrete approximation, then for the laws by measure determination. Composing the kernels gives stationarity under $`\bigotimes_j K^{L_j}`$ where $`L_j`$ is the positive circuit length.

### Mixing from the marginal theorem

On $`L^2(\rho)`$ the kernel $`K`$ is a self-adjoint contraction. At finite degree, right multiplication of a uniform permutation by an independent random transposition with replacement gives an exchangeable pair of permutations by involutivity. Take their ranked lengths. The uniform permutation limit and the same discrete approximation give the symmetry for continuous tests, hence for square-integrable tests by density and stationarity.

The only invariant probability on the unit-mass face for $`K^2`$ is $`\rho`$. Indeed, average such a probability with its one-step image. This gives a stationary probability for $`K`$, hence $`\rho`$ by [Diaconis, Mayer-Wolf, Zeitouni and Zerner, Theorem 5.1](https://arxiv.org/pdf/math/0305313#page=18). The [phase-average argument](PROOF.md#5-removing-the-phase-average) for two steps then identifies the original probability.

For bounded centered real $`f`$, put $`A=K^2`$. The Cesàro averages of $`A^h f`$ converge weakly in $`L^2`$ to zero. Indeed they are uniformly bounded by $`\lVert f\rVert_\infty`$, have weakly convergent subsequences by Hilbert space weak compactness, and every weak limit is centered, bounded by the same constant and fixed by $`A`$ by telescoping. Adding a small multiple of this limit to the density one gives an invariant probability by self-adjointness, so the limit vanishes. Now
```math
\langle f,A^h f\rangle=\lVert K^h f\rVert_2^2
```
is nonincreasing with Cesàro mean zero. Thus $`K^h f`$ tends to zero in norm.

For a stationary joint law with the prescribed marginals, integrate a product of bounded tests after $`h`$ iterations of the product kernel. Each test becomes $`K^{hL_j}f_j`$, tending to its mean in marginal $`L^1`$. Telescoping the bounded product gives the product of the means, regardless of any initial dependence. This proves the independence of the unmarked partitions.

## 3. Recording lengths modulo a fixed integer

Attach to each cycle the residue of its length modulo $`m`$. Represent a marked partition by $`m`$ decreasing rows, one per residue, with total mass one. Use the sum of the row distances in $`\ell^1`$. These laws are tight. The mass beyond the first $`k`$ entries in every row combined is at most the tail after the largest $`k`$ parts overall. Thus marginal tightness from Section 2 controls every row tail, and the operation of forgetting the residues and sorting is continuous.

The limiting marked kernel $`K_m`$ uses the same picks as $`K`$. At a merger add the residues. At a split of a part of residue $`a`$ use residues $`b,a-b`$ with $`b`$ uniform modulo $`m`$, independent of the split fraction. All residue arithmetic is modulo $`m`$.

For independent switches the discrete marked kernels converge to this kernel along every sequence of finite states converging in the row metric. Couple the two hit indices with their limits by the converging mass probabilities. A fixed index of positive limiting mass has integer length $`k`$ tending to infinity. On a double hit the directed distance is uniform on $`0,\ldots,k-1`$. Its quotient by $`k`$ and its residue tend jointly to independent uniforms on the unit interval and the residue group, by Riemann sums in each progression. Distance zero has vanishing probability. Sorting each row is nonexpansive in the sum norm, so the outputs converge in law. Truncate the hit indices first to a finite set of arbitrarily large mass to justify the argument over all indices. The same coupling gives continuity of the limiting kernel. The convergence extends to any fixed number of steps by iteration, for instance by realizing convergent input laws with almost sure convergence on the separable complete row space and applying bounded convergence to the one-step expectations.

### Why the word switches retain the residues

A small change in a gap can change its residue. Use the coloring lemma again with an extra coordinate. On every cycle longer than $`b=\lfloor\delta n\rfloor`$, choose an origin, order the labels around the cycle and color by the arc and the position modulo $`m`$ from that origin. Give all shorter cycles one neutral color. The palette permutation adds one modulo $`m`$ inside each arc and fixes the neutral color. It fails only at arc boundaries, a bounded number for fixed mesh. This time a negative wrap requires subtracting one in that coordinate when replacing $`c_L`$ by a function of $`c_0`$.

Couple all endpoint colors as before. Discard any neutral hit and any pair of marks in the same arc within a circuit, even if their residues differ. For independent endpoints the latter cost is at most $`\delta\binom{2r}{2}`$ per circuit. The former cost vanishes in the successive limits. Indeed the fraction of labels in short cycles is at most $`k\delta`$ plus the mass after rank $`k`$, and Section 2 controls this latter tail in expectation for large $`k`$.

On success, each mark moves inside a fixed arc by a multiple of $`m`$. Orders around each old cycle agree. Each circular gap therefore changes by a multiple of $`m`$ of magnitude at most $`2b`$, since both gaps include the same wrap contribution if any. New lengths are sums of the corresponding gaps after the matching of marks. Thus each new length has the same residue in both models, untouched cycles coincide, and the total normalized discrepancy before sorting is at most $`4rb/n`$. This proves the marked comparison.

Consequently each joint subsequential limit of the marked partitions is stationary under
```math
Q_m=\bigotimes_j K_m^{L_j}.
```
As before, first get stationarity for the kernel of each generator, allowing zero occurrences, then compose. The unmarked joint law is already the product of $`\rho`$ by Section 2.

## 4. The residues on large parts become independent

Start from any $`Q_m`$-stationary law whose unmarked projection is the product of $`\rho`$. Run the product dynamics for $`h`$ rounds, using independent randomness in the different circuits. We show that in the terminal state the residues on any fixed number of largest parts are independent uniforms, independent also of all the terminal masses. Ties in the unmarked rankings have probability zero by the continuous stick fractions. All arguments can use fixed tie breaking on the null set.

Work first in one circuit. Keep track of components, starting with one component per initial part. A split puts both children in the parent's component. A merger joins the components of the two parts if distinct. Every component has the same total mass and the same total residue as the union of its initial parts. At finite times each component involves only finitely many parts.

Condition on all initial masses and residues and the entire unmarked history of the moves, including the hit indices and split fractions. These choices use no residue information. Within each component the current residues are uniform among assignments with the prescribed sum. They are conditionally independent between components and between circuits. This is true initially. For the induction, the following are the fibers of each update.

- Splitting introduces one fresh uniform residue. Given the output there is just one old value for the parent and one choice of the fresh residue.
- Merging two parts of the same component has exactly $`m`$ possible preimages per output. One old value is free and the other must complete the sum.
- Merging across two components has exactly one preimage for every output with the combined sum. Subtract the unchanged residues on each side from that side's prescribed sum to recover its old value.

In particular every proper subset of the current parts of any component has independent uniform residues. One unobserved part suffices to absorb the sum constraint.

### One component contains more than the observed parts

Fix a number $`k`$ of ranks and an error tolerance $`\varepsilon>0`$. Choose $`\eta>0`$ so that at stationarity the $`(k+1)`$st largest mass exceeds $`\eta`$ except with probability below $`\varepsilon`$. This uses the infinitely many positive stick pieces. Choose a finite number $`b`$ of initial ranks carrying more than $`1-\eta`$ of the mass except with probability below $`\varepsilon`$.

The first $`b`$ initial ranks belong to a common component eventually almost surely. Indeed, conditional on their positive initial masses, while the components containing ranks 1 and $`i`$ are distinct, the probability to join them in the next move is at least twice the product of their two initial masses. Components only grow. Apply the resulting geometric bound to each of the finitely many $`i`$. The number $`h L_j`$ of moves tends to infinity on every circuit.

Hence, up to probability at most $`2\varepsilon+o(1)`$, a component of mass greater than $`1-\eta`$ contains the first $`k+1`$ terminal parts. No outside part can have mass greater than $`\eta`$. On this event the first $`k`$ residues have the independent uniform law conditional on the history, with at least one part to spare. Intersect the events for the finitely many circuits. The exceptional probability tends to zero as $`h`$ increases and then $`\varepsilon`$ decreases. For any bounded test of the terminal masses and these finitely many residues, the error from replacing the residues by fresh uniforms is bounded by twice its sup norm times this exceptional probability. Stationarity makes the terminal law independent of $`h`$. The replacement is therefore exact in that law for every $`k`$. This determines the full marked law, proving uniqueness and thus convergence.

## 5. Independence from fixed short-cycle counts

Consider any events $`E_n`$ determined by the input permutations whose indicators change with probability tending to zero under the single switch of each used generator. Pass to a subsequence on which their probabilities tend to $`p>0`$. The conditional marked laws given $`E_n`$ are tight by domination. They obey the same stationarity equations in the limit. Indeed replacing the indicator evaluated after a switch by its old value costs at most the probability of a change times the test bound. The coupling errors still tend to zero after division by the event probability. The comparison process uses fresh independent switches conditional on the old inputs.

Each unmarked marginal of a conditional limit is dominated by $`\rho/p`$ by testing with nonnegative continuous functions. It is invariant under $`K^{L_j}`$. The mixing estimate of Section 2 implies that it equals $`\rho`$, since the expectations of the iterated tests converge to their $`\rho`$-means even under this bounded density. The product argument and Section 4 now give the same marked law as without conditioning. When the event probabilities tend to zero, the corresponding covariance of a bounded test tends to zero trivially.

Events determined by the short counts in the theorem satisfy the switch condition. For a root and any fixed bound $`D`$, a switch touches an old cycle of length at most $`D`$ with probability tending to zero. Each pulled-back endpoint is marginally uniform conditional on the old permutations and the expected total mass of such cycles tends to zero by Section 2. The same estimate holds for the reverse switch since the changed input tuple and the switching labels again have the independent uniform law. A cycle that contains no endpoint of the right factors is unchanged. Thus, outside these two exceptional events, the multiset of short lengths is unchanged in both directions. This applies simultaneously to the finite family. A cycle of length at most $`D`$ in the $`d`$th power can only arise from a root cycle of length at most $`dD`$, so it covers powers too.

## 6. From roots to all words

Conjugation and inversion do not change ranked lengths. On a cycle of length $`q`$, the $`d`$th power acts by addition of $`d`$ modulo $`q`$. It has $`\gcd(q,d)`$ orbits of size $`q/\gcd(q,d)`$. This number of orbits depends only on the residue modulo $`m`$. On the marked row space the prescribed subdivision for each output is continuous. Pair entries within each residue row in order. Subdividing both entries into the same number of pieces preserves their total discrepancy, and sorting does not increase the sum distance. Applying these finitely many maps to the joint limit proves the ranked assertion.

The conditional convergence of Section 5 passes through the same maps. If the supremum in the theorem did not tend to zero, choose a subsequence and events witnessing a fixed positive discrepancy. Extract a further subsequence on which the event probabilities converge. The conditional conclusion for a positive limiting probability, or the trivial bound at zero, gives a contradiction.

Finally the input distribution is invariant under simultaneous conjugation, so the cycle through 1 for any single word has the size-biased length law. For bounded continuous $`f`$ on the unit interval, the map $`x\mapsto\sum_i x_i f(x_i)`$ is continuous on mass-one partitions in the sum norm, by truncating the tail. Size bias after subdivision amounts to choosing the original part by mass and dividing its mass by its number of children. The chosen residue remains independent uniform. The size-biased original mass is uniform on the unit interval by [the stick moments](PROOF.md#4-no-mass-is-lost). This proves the last assertion.
