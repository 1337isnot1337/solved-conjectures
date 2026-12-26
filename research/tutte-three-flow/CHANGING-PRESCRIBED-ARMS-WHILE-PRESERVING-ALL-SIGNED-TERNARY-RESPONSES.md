# Changing prescribed arms while preserving signed ternary flows

Let $`Q`$ be a connected bridgeless loopless quintic multigraph. A signed edge set $`D`$ means that we want equal outward ternary currents at the two ends of each edge in $`D`$ and opposite outward currents elsewhere. All currents are nonzero and conserve at each vertex. Prescribe one incidence $`a_v`$ at every vertex. Choose a partner there, move the two incidences to a degree-two vertex, and suppress it. A connected choice must give one cubic graph on all the original sites and no separate circuit of through edges.

**For every attainable signed edge set and every prescription, a connected choice carries that signed flow condition.** Starting from a witness, the construction takes polynomial time. Once a connected choice works, changing a prescription at a single site needs at most one local change of partner. All previous pairs elsewhere stay in place. This holds even if a signed flow requires arbitrarily many equal-end edges. For the ordinary flow it constructs a connected bipartite smoothing. [Ordinary smoothings and the rank of their pair equations](PRESCRIBING-ONE-INCIDENCE-IN-EVERY-BIPARTITE-CUBIC-SMOOTHING.md).

## One switch with a unique answer

Write $`C=\mathbb F_2^{E(Q)}/\mathrm{cut}(Q)`$, and let $`e_i`$ be the class of the unit edge vector at incidence $`i`$. Each ternary star has four currents of its majority sign and one of the opposite sign. Let $`m_v`$ be that minority incidence. This profile realizes $`D`$ if and only if

```math
                 \sum_v e_{m_v}=[\mathbf 1+\mathbf 1_D]\quad\text{in }C .
```

Indeed, in a bit representation of signs, the sum of the two minority bits on an edge must equal one plus its defect bit plus the difference of its endpoint majority signs. A cut gives exactly those differences. Connectedness determines all majority signs up to global reversal.

For a box of allowed pairs $`\{b_v,c_v\}`$, the attainable classes in the box are the translate of the span of the columns $`e_{b_v}+e_{c_v}`$ by $`\sum_v e_{b_v}`$. If the target is in that translate, the number of profiles is $`2^{n-r}`$, where $`n=|V(Q)|`$ and $`r`$ is the column rank. Otherwise it is zero. Splitting all pairs imposes one equation on native binary cycles per site. The dimension of the cycle space thus drops by $`r`$. The split graph has $`n`$ additional vertices and the same edges, so it has $`n+1-r`$ components, including detached circuits. Therefore **odd count means exactly one profile and a connected split**. A signed flow in that box passes through each selected pair, since it contains one minority and one majority.

To get an initial odd box, take any supplied minority profile $`m`$. Choose an alternate at each vertex so the columns $`e_{m_v}+e_{t_v}`$ are independent. Such alternatives exist by [the cographic rank inequality and Rado's theorem](DETECTING-EVERY-QUINTIC-THREE-FLOW-BY-COLOURING-PARITIES-OF-FIFTEEN-VERTEX-CELLS.md#separating-all-feasible-minority-profiles), whose rank calculation uses only bridgelessness and degree five. A linear matroid and a partition matroid on the labelled candidates give a polynomial-time transversal algorithm. Its box is connected and contains the supplied profile.

Suppose now that a required incidence $`a`$ lies outside the current pair $`\{b,c\}`$ at one site. For every possible minority value $`i`$ we have

```math
 \mathbf 1[i\in\{b,c\}]
      =\mathbf 1[i\in\{a,b\}]+\mathbf 1[i\in\{a,c\}]
                                      \quad\text{in }\mathbb F_2 .
```

Sum this identity over the profiles realizing the target, with the pairs at all other sites fixed. The old count is odd, so **exactly one** replacement has odd count. Test it by binary elimination. The resulting box again gives one connected cubic graph, may change the realizing profile, and keeps the very same signed condition on the original edges. Repetition prescribes all $`n`$ arms. Equivalently, for a fixed prescription, the entire native support is the union of the affine spaces of the connected boxes with that prescription. No enumeration of bisections is required once a witness is given.

There is a local description of all successful replacements. With the other $`n-1`$ columns of an odd box held fixed, take their quotient in $`C`$ and subtract the base contribution at those other sites from the target. Mark the incidences whose projected edge vector equals the remaining target. A new pair works exactly when it has one marked and one unmarked incidence. Thus the successful pairs at the site form a complete bipartite graph on its five incidences. Each nonempty coordinate line has at least four successful pairs. By induction on the number of coordinates a nonzero array of these tests has at least $`4^n`$ successful boxes among the $`10^n`$ unordered pair choices. To see the induction, one nonempty line gives at least four nonzero slices, each of which inherits the line bound.

## Exact preservation of the cost of correcting edges

Fix a desired signed edge set $`D_0`$ and give the physical edges nonnegative costs $`w_e`$. Define the native optimum as the least cost of a set $`F`$ for which $`D_0\mathbin\triangle F`$ admits a ternary flow. In a connected smoothing the open trails $`T`$ partition all physical edges. Give its cubic edge $`T`$ the sign $`|T\cap D_0|\bmod2`$ and the cost $`\min_{e\in T}w_e`$. A cubic edge is satisfied by a binary vertex colouring if its ends differ for sign zero and agree for sign one.

**The native optimum equals the minimum total cost of unsatisfied cubic edges over all connected smoothings with the prescribed arms and all binary colourings.** For one smoothing a through pair has opposite outward signs. Across a trail, its internal pairs and the ordinary edge reversals cancel in pairs, so the required difference of the two endpoint signs is $`1+|T\cap D_0|`$ modulo two. When the cubic condition is violated, change one cheapest physical edge on that trail. This lifts the endpoint signs to a signed ternary assignment at exactly that cost. Conversely, take an optimal physical correction $`F`$ and use the first theorem for $`D_0\mathbin\triangle F`$. Its cubic colouring violates the condition for $`D_0`$ precisely on trails where $`|T\cap F|`$ is odd, and their cubic costs sum to at most $`\sum_{e\in F}w_e`$. This proves equality, including for zero costs. When all costs are positive, each edge of this optimal $`F`$ must be alone on its trail among $`F`$ and must be cheapest there. Otherwise the same cubic colouring would lift to a cheaper physical correction.

In particular, for unit costs and ordinary edges the minimum edge bipartization number over the connected cubic smoothings is independent of all the prescribed arms. Its exact value is

```math
   \min_{\sigma\in\{-1,1\}^{V(Q)}}
       \max_{X\subseteq V(Q)}
       \left(\frac32\left|\sigma(X)-\sigma(V(Q)\setminus X)\right|
                         -|\delta_Q(X)|\right).
```

To see this, temporarily fix arbitrary majority signs $`\sigma`$. At a site $`v`$ choose exactly $`b_v=(5+3\sigma_v)/2`$ of the incident half-edges to be outward. Put one token at each physical edge and provide $`b_v`$ slots at its owner $`v`$, with either endpoint eligible to take its edge token. Hall's deficiency formula gives the least number of uncovered tokens as

```math
             k=\max_X\bigl(|E(Q[X])|-b(X)\bigr).
```

Any choice of outward half-edges leaves at least $`k`$ edges with neither end outward. Conversely start with a maximum token matching and declare the assigned half-edges outward. Fill each unused slot from still unchosen incidences at its own vertex. No vertex with a free slot can meet an uncovered token, or the matching could have been enlarged. Thus exactly $`k`$ edges have neither end outward. If $`t=b(V(Q))-|E(Q)|=3\sigma(V(Q))/2`$, the number with both ends outward is $`k+t`$ by counting all outward halves. The least number of defective edges at these signs is $`2k+t`$. Substitution and complementation give the displayed formula after minimizing over signs. At a bisection its inner expression gives the [usual bisection cut formula](THE-MINIMUM-NUMBER-OF-MONOCHROMATIC-ROUTED-TRAILS.md#matching-orientations-and-the-cut-formula). A value at most two forces the minimizing signs to balance, since the empty shore alone gives $`3|\sigma(V(Q))|/2`$ and the total sign sum is even.

## Keeping specified majority signs

One can also require majority signs at a nonempty set $`P`$ of sites. In this version every component of the split graph can be required to contain a specified site. In particular there are at most $`|P|`$ cubic components and no detached circuits. Use the finer quotient by cuts of switches that vanish on $`P`$, and add to the target the cut of any extension of the pinned signs. The resulting class characterizes exactly the allowed minority profiles. The starting independent columns stay independent in this finer quotient, and the same parity switch applies. Given any attainable pinned box, each split component with no pin allows an independent simultaneous reversal of its half-edge signs. Conversely the phases on components determine all signed assignments by propagation along trails. With a nonempty pin set each minority profile determines its signs uniquely on the original graph. The count in a nonempty box is therefore two to the number of pin-free components. Oddness proves the claim. With one pin this recovers connectedness and allows a chosen global normalization.

The [exact verifier](verify_signed_ternary_smoothing_switches.py) compares binary switching with native star assignments and weighted corrections. The ordinary target still requires proving that every five-edge-connected quintic graph attains zero optimum.
