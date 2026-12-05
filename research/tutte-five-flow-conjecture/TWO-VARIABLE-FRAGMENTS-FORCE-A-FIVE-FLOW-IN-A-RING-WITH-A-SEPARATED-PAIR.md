# Two variable fragments force a five-flow in a ring with a separated cap pair

In a ring of six-port fragments, cap the three inputs and three outputs of each fragment separately with cubic vertices. Assume every capped graph admits a nowhere-zero five-flow. Suppose one capped graph has a proper three-edge-coloring in which the two caps belong to different circuits in each of the three two-color factors.

**If two other fragments can each send some input category to two different output categories, the whole ring has a nowhere-zero five-flow.** The fragments can have arbitrary sizes and positions, and all other capped graphs need only admit a five-flow. On success each interface carries total zero. A category of a balanced nonzero triple $`(a,a,-2a)`$ records its exceptional position and its repeated magnitude $`\{a,-a\}`$. Raw amplitudes differing by sign count as the same category.

Consequently in a failing ring with a separated fragment, **at most one other actual fragment has a choice of output category**. If one such fragment occurs, every remaining fragment transmits exact currents by permuting the ports and multiplying by a single fixed sign. This bounds the number of pieces making genuine choices, even if the ring has arbitrarily many interfaces. The previous [transfer theorem and closing law](A-FINITE-TRANSFER-CORE-AND-NONVANISHING-FOR-RINGS-OF-SIX-PORT-GRAPHS.md#the-possible-transport-with-one-separated-pair) is used below.

## Two physical facts

Identify the port labels using the separating coloring. Every positive entry of a cap-flowable fragment's category transfer belongs to a supported equivariant permutation
```math
 (j,m)\longmapsto(\pi j,m+u_j)
```
on three labels and two magnitude classes $`m\in\mathbb F_2`$. Indeed its normalized label transfer is doubly stochastic and every positive label entry lies on a supported perfect matching. The supported ratios on the three matched label pairs can be selected independently for this permutation. Scalar multiplication transports its entries to both input magnitudes. Joining fragments composes their supports. An open arc of fragments is itself a physical fragment: its interface totals all equal the end total, and the uniform positive row sums ensure its capped graph admits a five-flow.

If the ring fails, every supported permutation through the closing arc belongs to the six-element set
```math
 K=\{k_\pi:\pi\in S_3\},\qquad
 k_\pi(j,m)=(\pi j,m+\mathbf1_{\{\pi j=j\}}).
```
In fact the exact transfer of the closing arc obeys the stronger physical law proved in the linked note. Its normalized response is a mixture of the label identity with equally likely amplitude ratios $`2,-2`$, a cyclic rotation of the labels with a fixed ratio in $`\{1,-1\}`$, and the inverse rotation with its own fixed ratio in $`\{1,-1\}`$. Any of the three weights can be zero. In particular each moved label pair allows at most one exact sign; if any unchanged label can occur, unchanged labels occur at all three positions. The same uniformity holds for each direction of rotation.

A second physical constraint applies to any open arc. Write $`\chi`$ for the quartic character with $`\chi(-2)=\mathrm i`$. Form its matrix $`P`$ with entry at $`i,j`$ equal to the conditional probability of each output/input repeated-amplitude ratio, weighted by its $`\chi`$ value and summed over outputs at label $`j`$, given input label $`i`$. Then
```math
 \det P\ \text{is real}.
```
Indeed $`V^* P V`$ is real for the invertible $`V=J+(\mathrm i-1)I`$, where $`J`$ is the three-by-three all-ones matrix. For a pair of physical edges the flow counts with ratio $`2`$ and $`-2`$ are equal by the four-port partition identity; the entries of $`V^*PV`$ are three times the quartic means of such edge ratios. Taking determinants multiplies $`\det P`$ by the positive number $`|\det V|^2`$. [Ordinary edge counts and the quartic matrix](ORDINARY-FLOW-COUNTS-DETECT-DETERMINISTIC-SIX-PORT-TRANSFERS.md#a-transfer-bound-from-the-nontrivial-multiplicative-characters)

## Products inside the six candidate permutations

Let $`h(j,m)=(\rho j,m+u_j)`$ be a nonidentity equivariant category permutation. Composition is read from right to left. For $`k_\pi`$ and $`hk_\pi`$ both to lie in $`K`$ one needs
```math
 u_j=\mathbf1_{\{\pi^{-1}j=j\}}+\mathbf1_{\{\pi^{-1}j=\rho j\}}\pmod2 .
```
At a fixed point of $`\rho`$ the bit must vanish. At a moved point it is one exactly when $`\pi^{-1}j`$ is one of $`j,\rho j`$. A nontrivial translate therefore overlaps $`K`$ in at most two elements, as follows directly from the action on the three labels.

* If $`\rho`$ is the identity, any nonzero bit is impossible.
* If $`\rho`$ transposes $`j,k`$ and fixes $`l`$, the two moved bits cannot both vanish: both inverse images would be $`l`$. When both bits are one the two possible $`\pi`$ are the identity and $`\rho`$. If exactly one bit vanishes its inverse image is forced to $`l`$ and at most two permutations remain.
* If $`\rho`$ is a three-cycle, the zero bits must be precisely the agreement positions of $`\pi^{-1}`$ with $`\rho^{-1}`$. Three labels have two derangements, one permutation with any specified single fixed point, and just one with all three fixed. Two choices can therefore occur only when all three bits are one. Then $`h=A\rho`$, where $`A`$ reverses magnitudes without permuting labels. The two possibilities for $`k_\pi`$ are $`A`$ and the plain inverse rotation $`\rho^{-1}`$, and their images under $`h`$ are the plain rotation $`\rho`$ and $`A`$.

The right-translate bound follows by inversion, since $`K`$ is inverse-closed.

## The determinant rules out the last product

Suppose there are two fragments with a choice of output category along the closing arc. Divide the arc into two contiguous blocks each containing one. In either block, selecting fixed supported permutations at all other fragments shows that its transfer still supports two different category permutations. Write $`X,Y`$ for the complete supported-permutation sets of the two blocks in composition order. Failure gives $`XY\subseteq K`$. The left-translate bound yields $`|Y|\le2`$ by taking two distinct members of $`X`$; the right-translate bound yields $`|X|\le2`$. Thus both sets have exactly two members. Their four products cover the entire category support of the closing arc because every positive transition in each block belongs to one of its supported permutations.

Write $`X=\{x,x'\}`$ and $`h=x'x^{-1}`$. The two members of $`xY`$ and their two images in $`hxY`$ all lie in $`K`$. If $`\rho`$ transposes $`j,k`$ with both moved bits one, the only two products are $`A,k_\rho`$. These fix label $`l`$ on every transition while permitting moved transitions at the other two labels, contrary to the closing law. If exactly one moved bit vanishes, no product fixes all labels and none fixes label $`l`$: the inverse image of one of $`j,k`$ is $`l`$, and left multiplication by $`\rho`$ still sends $`l`$ to a moved label. Some product does fix a label, since the four products include a permutation whose underlying permutation is odd, hence a transposition. Thus unchanged labels occur at some but not all positions, also contrary to that law.

The remaining possibility is $`h=A\rho`$ with $`\rho`$ a three-cycle. The four products, in two rows, are $`A,\rho^{-1}`$ and $`\rho,A`$. The rotations at opposite corners both occur with a single exact amplitude ratio at every label. It follows that each of the two category matchings of each individual block also gives a single exact ratio at every label. Indeed each matching occurs in a rotation corner; if one of its label transitions admitted two signs, scalar equivariance of the other block would give both signs on the corresponding closing rotation. The other composition through the opposite corner cannot create a negative count to cancel this.

Consider the physical block with transports $`x,x'`$. Their underlying label permutations differ by the three-cycle $`\rho`$, so their two matchings are disjoint and their union is one alternating six-cycle. Its only perfect matchings are the two indicated ones. Consequently the determinant of its quartic matrix has exactly two nonzero permutation terms, one from each matching. Each term is a nonzero real number if the matching switches magnitude an even number of times, and a nonzero purely imaginary number if it switches an odd number of times. This uses the unique exact ratio on each supported label pair. The parity of the number of switches adds under composition, since label permutations only reorder switches. The parity for $`h=A\rho`$ is odd, so the two determinant terms have opposite parities. Their sum has nonzero imaginary part, contradicting physical reality. This proves the theorem.

If exactly one closing fragment has a choice of output category, some closing transport moves a label. The closing law then gives a rotation with uniquely signed transitions through every label. A categorically deterministic intervening fragment either transmits exact signed currents by a port permutation and one fixed sign, or admits both output signs at every input, by [single-valued transfer rigidity](ORDINARY-FLOW-COUNTS-DETECT-DETERMINISTIC-SIX-PORT-TRANSFERS.md#exact-single-valued-transfers-preserve-magnitudes). The latter would give both signs along a rotation transition, a contradiction. Thus the potentially failing arc consists of one variable fragment together with exact signed port permutations.

## Proper six-shores in a minimum counterexample

The argument also excludes a configuration inside an arbitrary graph. Suppose a cyclic six-shore of a minimum cubic counterexample splits into a chain of cap-flowable fragments containing one separated fragment and two further fragments with a choice of output category. Use the opposite shore as one more closing fragment, grouping its ports according to the two ends of the chain. It is connected and internally bridgeless: the two cyclic shores of a width-six bond have distinct socket owners and minimum internal degree two, and an internal bridge would separate a cyclic piece with at most three sockets from the rest at physical width at most four. Each capping edge has a return path via another edge of its tripod. Capping the opposite shore therefore gives a smaller bridgeless cubic graph and its five-flow follows from minimality. The ring theorem would then flow the original graph. [Connectivity of the opposite shore](NO-BIPARTITE-SHORE-AT-A-CYCLIC-SIX-EDGE-CUT.md#minimal-shores-and-boundary-matchings)

The result leaves the case where one variable fragment is surrounded by exact signed transports, and the case where all closing fragments are deterministic on categories. It uses the stated triple interfaces and gives no decomposition of every bridgeless graph. The [exact group and determinant check](verify_two_variable_cap_fragments.py) verifies the translate bound, the four-product support conclusion and the phase obstruction.
