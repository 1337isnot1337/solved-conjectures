# Review of matchings versus stars with one edge subdivided

OpenAI Codex and Cinna Davis · 26 December 2026

We use the notation of <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-subdivided-stars/PROOF.md>. The main theorem minimizes the number of edges in an arbitrary finite simple host. Connectivity in the application is a property of the **blue target**.

## The earlier formula for the same tree

Roland Lortz and Ingrid Mengersen, *Size Ramsey results for paths versus stars*, Australasian Journal of Combinatorics **18** (1998), 3–12, identify the tree $`S_{1,3}=T_3`$ in [Section 3, p. 10](https://ajc.maths.uq.edu.au/pdf/18/ocr-ajc-v18-p3.pdf#page=8). Their [Table 1, p. 11](https://ajc.maths.uq.edu.au/pdf/18/ocr-ajc-v18-p3.pdf#page=9) tabulates the unrestricted value eight for $`2P_2`$ against $`S_{1,3}`$. They omit the case analysis. This entry and Si’s Theorem 2.2.4 together cover all $`t=2`$ cases here.

Yuan Si, *Size Ramsey Numbers Involving Double Stars and Brooms*, Georgia State University, M.S. thesis (2021), <https://doi.org/10.57709/23973288>. A double star $`D(m,n)`$ has adjacent centers of degrees $`m+1,n+1`$. The path in $`B(m,n)`$ has $`m`$ edges and shares an endpoint with the center of $`K_{1,n}`$. See <https://scholarworks.gsu.edu/server/api/core/bitstreams/1ab1d631-9abb-4c4c-8304-7c4b646fc347/content#page=17> and <https://scholarworks.gsu.edu/server/api/core/bitstreams/1ab1d631-9abb-4c4c-8304-7c4b646fc347/content#page=28>. Thus $`P_2=K_2`$ and

```math
T_d=D(1,d-1)=B(2,d-1).
```

- Theorem 2.2.4, p. 15, gives $`\hat r(2P_2,D(1,n))=2n+4`$ for $`n\ge3`$. This gives $`t=2,\ d\ge4`$. See <https://scholarworks.gsu.edu/server/api/core/bitstreams/1ab1d631-9abb-4c4c-8304-7c4b646fc347/content#page=25>.
- Theorem 2.2.6, p. 16, gives $`\hat r(tP_2,D(1,n))=t(n+2)`$ for $`t\ge2`$ and $`n\ge\lceil(t^2+3t-2)/2\rceil`$. Substituting $`n=d-1`$ gives $`d\ge t(t+3)/2`$, since $`t(t+3)`$ is even. See <https://scholarworks.gsu.edu/server/api/core/bitstreams/1ab1d631-9abb-4c4c-8304-7c4b646fc347/content#page=26>.

Si's proof on p. 17, <https://scholarworks.gsu.edu/server/api/core/bitstreams/1ab1d631-9abb-4c4c-8304-7c4b646fc347/content#page=27>, first uses Lemma 2.2.5 to bound the number of possible centers by $`t`$ in a host with $`(d+1)t-1`$ edges. It handles adjacent centers or centers with a common neighbor together, then counts edges off the centers when their closed neighborhoods are disjoint. The uniform proof uses these observations. It replaces the bound on the number of centers by a domination argument and a maximum matching among centers with overlapping neighborhoods.

The earlier count can fail when $`d`$ is fixed. For $`d=3,\ t=2`$ start with a path of three vertices. Attach two leaves to each end and one to the middle. This seven-edge host has three vertices of degree three. Selecting the middle vertex meets every copy of $`T_3`$.

The same ranges appear in Si's seminar of 10 May 2021, Theorems 2.2 and 2.3, <https://www.cantab.net/users/henry.liu/Yuan%20Si%2010-5-21%20GZDM%20seminar%20slides.pdf#page=18> and <https://www.cantab.net/users/henry.liu/Yuan%20Si%2010-5-21%20GZDM%20seminar%20slides.pdf#page=24>. The announcement credits joint work with Yaping Mao, Ingo Schiermeyer and Ning Song, <https://www.cantab.net/users/henry.liu/Yuan%20Si%2010-5-21.pdf#page=1>. The thesis asks about matchings versus general double stars in Section 4.2, <https://scholarworks.gsu.edu/server/api/core/bitstreams/1ab1d631-9abb-4c4c-8304-7c4b646fc347/content#page=36>. The theorem here treats the case with one leaf on the smaller side and at least two on the other. Double stars with at least two leaves on each side and brooms with longer handles lie outside its scope.

**Priority limitation.** Si's *Size Ramsey numbers of forests versus brooms*, Asian-European Journal of Mathematics **18** (2025), 2450136, <https://doi.org/10.1142/S1793557124501365>, is directly relevant because of the identity with $`B(2,d-1)`$. The abstract in <https://api.crossref.org/works/10.1142/S1793557124501365> omits the formulas. The records at <https://api.openalex.org/works/W4405400176> and <https://api.zbmath.org/v1/document/8121651> did not supply the theorem statements. We could not verify the full article. Its scope cannot be inferred from the division into chapters in the thesis. We leave priority open.

## Two different limits

P. Erdős and R. J. Faudree, *Size Ramsey numbers involving matchings*, in *Finite and Infinite Sets* (1984), 247–264, <https://doi.org/10.1016/B978-0-444-86893-0.50019-X>. The definition is on p. 247, <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=1>. Their Theorem 1 on p. 249, <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=3>, already uses the deletion of a high-degree vertex. The graph $`K_{1,d}+e`$ there has an edge between two leaves, hence a triangle and a universal vertex. It and $`T_d`$ have equally many edges, have no isolates and are nonisomorphic. Neither contains the other.

Theorem 14 and the discussion on p. 259 give the fixed-target limit and its equality criterion, <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=13>. The question after Theorem 15 on p. 260 asks for an infinite family with $`|V(G_n)|=n`$, $`\Delta(G_n)\lt n-1`$ and $`\hat r_\infty(G_n)=1`$, <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=14>. It does not require connectivity. For a target with an edge the order-two requirement is impossible. With isolates allowed the first possible order is three, and with connectivity it is four.

Yaping Mao, *The Erdős–Faudree Problems and the Isolate-Free Core*, v1 (17 April 2026), <https://arxiv.org/abs/2604.16012>. Lemma 2.5 and Corollaries 2.6–2.7 show why adding isolated vertices to a target preserves every matching size Ramsey number, <https://arxiv.org/pdf/2604.16012#page=6>. One can add isolated vertices to a host at no edge cost, and a copy of the padded target contains a copy of the original. Thus one edge with $`n-2`$ isolates gives equality at every $`n\ge3`$.

Mao explicitly distinguishes pointwise equality from convergence in the order, <https://arxiv.org/pdf/2604.16012#page=3>. Corollary 3.6 gives connected bipartite graphs with $`\hat r_\infty(G_n)\to1`$ as $`n\to\infty`$, <https://arxiv.org/pdf/2604.16012#page=11>. For the trees here the degree bound of Proposition 3.2, <https://arxiv.org/pdf/2604.16012#page=7>, gives $`dt+1`$. Dividing by $`(d+1)t`$ and passing to the limit in $`t`$ gives a lower bound $`d/(d+1)`$. This alone approaches one as $`d`$ grows. At any fixed $`d`$ it still allows a strict saving. Si's verified ranges also leave arbitrarily large $`t`$ untreated at fixed $`d`$. The uniform formula gives equality for every $`t`$ at that same $`d`$.

There is a further reason to focus on connectivity. If an isolate-free target $`G`$ has $`k\ge2`$ components and $`e`$ edges, identify one chosen edge of each component with a common edge, keeping all other vertices separate. This makes a graph with $`e-k+1`$ edges containing each component. In $`t+k-1`$ disjoint copies, avoiding a red matching of size $`t`$ leaves at least $`k`$ entirely blue copies. Take one component from each to obtain $`G`$. Consequently

```math
\hat r_\infty(G)\le\frac{e-k+1}{e}\lt 1.
```

Thus any isolate-free example with ratio one must itself be connected.

## Checks on the deletion proof

**Domination.** The external input is E. F. Shan, M. Y. Sohn, X. D. Yuan and M. A. Henning, *Domination number in graphs with minimum degree two*, Acta Mathematica Sinica, English Series **25** (2009), 1253–1268, Theorem 2 on p. 1254, <https://doi.org/10.1007/s10114-009-7617-6>. The text at <https://www.researchgate.net/publication/242978586_Domination_number_in_graphs_with_minimum_degree_two> gives $`8\gamma\le3n+n_2`$ for minimum degree at least two, with $`n_2`$ counting vertices of degree exactly two. The graph may be disconnected. Joining four copies pairwise raises even a marked vertex of residual degree zero to degree three. No unmarked vertex loses a neighbor on passing to the remainder, and only marked copies can receive help from other copies. At $`d=3`$ the original weights are exactly $`5/8,1/2,3/8`$. A degree-three support and one of its leaves pay exactly one.

**Maximum matching.** A maximal matching alone can fail the estimate $`p\le(d-1)m`$. Take a double star with $`d-1`$ leaves at each center. Subdivide every edge once and give each original leaf $`d-1`$ new private leaves. The original vertices are precisely the degree-$`d`$ vertices, and their common-neighbor graph is the initial double star. Its central edge alone is a maximal matching with $`p=2(d-1)`$. A maximum matching excludes the replacement of a matched edge by two disjoint edges. The resulting surplus in the proof is $`(d-1)m-p`$. If one witness serves several pairs, the number of selected vertices only falls.

**Actual deletion at a contact.** For $`d=3`$, take the path $`u,b,x,y`$ and attach two leaves at $`u`$, one at $`x`$ and two at $`y`$. The graph $`H`$ in Section 3 is the single edge $`xy`$. Selecting $`y`$ dominates it, yet the arm $`u,b,x`$ survives with both other leaves of $`u`$. Prescribing $`x`$ eliminates this arm. The distinction explains why all contacts in the proof are defined in the fixed graph $`F`$ and why the last dominating set must contain the contacted vertices.

**Accounting.** An active center left after the edges of $`F[B]`$ have been processed was active at every such step. Either endpoint chosen on a relevant edge destroys the path through that edge. When a vertex of current degree $`k`$ is removed from $`Q`$, the decrease of $`W`$ is $`d-k`$, exactly enough for up to $`d-k`$ distinct contacts. One witness per active center suffices, regardless of how many paths it has to this vertex. If that vertex is itself a leaf in a component larger than one edge, it can still be removed because its neighbor is not a leaf.

For a single-edge component contacted at both ends by just one active center, the surplus is $`d-3`$. Equality occurs on a five-cycle $`u,b,x,y,c,u`$ with one leaf added at each of $`u,x,y`$. At $`d=3`$ the only active center $`u`$ contacts both ends of $`xy`$ and the two selections cost all eight edges. With two or more active centers the two endpoints admit distinct representatives. Removing the whole component preserves degrees elsewhere. Empty sets of centers, empty remainders and edgeless hosts require no extra selections.

## An elementary check for degrees at least five

For $`d\ge5`$ the following independent argument proves the prescribed domination lemma without the external bound. It also gives an elementary proof of the infinite-family assertion. Keep the initial selections, remainder $`J`$, marks and degree weights of Section 2. It suffices to dominate the unmarked vertices within $`J`$ at expected cost at most the sum of the original weights on $`J`$.

Sample each vertex of $`J`$ with probability $`3/10`$. Simultaneously add all unmarked vertices whose closed neighborhoods missed the sample. With independent sampling the expected contribution of an unmarked vertex of original degree $`k`$ is

```math
f_k=0.3+0.7^{k+1}.
```

For $`d\ge6`$, $`f_2=0.643\le5/7\le w_2`$ and $`f_d\le0.3+0.7^7\lt3/7\le w_d`$. Convexity of $`f_k`$ and linearity of $`w_k`$ in $`k`$ give the intermediate inequalities. A marked vertex costs only $`0.3`$.

For $`d=5`$ take a maximal matching in $`J`$. Independently for each matched pair choose its first endpoint, its second or neither with probabilities $`0.3,0.3,0.4`$. Sample unmatched vertices independently with probability $`0.3`$. Use the same repair. A whole matched pair misses with probability $`0.4\le0.7^2`$, so $`f_k`$ remains an upper bound. For a matched unmarked vertex its own pair is in its closed neighborhood, improving the upper bound to $`0.3+0.4\cdot0.7^{k-1}`$.

At degrees two through five the weights are $`2/3,7/12,1/2,5/12`$. The four matched bounds are $`0.58,0.496,0.4372,0.39604`$, each leaving more than $`0.02`$ in weight. The unmatched bounds are $`0.643,0.5401,0.46807,0.417649`$. Only degree five exceeds its weight, by less than $`0.001`$. Each such unmatched unmarked vertex has a matched neighbor by maximality. Assign its excess to one such neighbor. No vertex receives more than five charges, and a marked recipient has still more spare weight. Thus the expected size is within the claimed bound, and some outcome attains it. Here maximality suffices because this matching is used only to separate unmatched vertices.

## Small targets

Theorem 3 of Erdős and Faudree explicitly treats $`C_4`$ in its induction, <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=5>. The displayed inequality on $`t`$ appears reversed in the scan. Theorem 15 includes the normalized conclusion. Section 5 of the proof establishes the finite formula directly. In the chord case the two endpoints left after one deletion have just one common alternative neighbor. A return path of length three avoiding the chord would require two distinct such vertices. In the chordless case the two residual leaf edges are distinct even if the leaves now have the same neighbor.

For completeness one can check the full $`P_4`$ formula of Erdős and Faudree, Theorem 2, <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=4>. Repeatedly select and delete vertices of degree at least three. The remaining components are paths, cycles and isolates. In a path on $`s\ge4`$ vertices delete every fourth vertex, using $`\lfloor s/4\rfloor\le2(s-1)/5`$ selections. On a cycle of length $`s\ge4`$ start at one vertex and select every fourth vertex in one traversal, using $`\lceil s/4\rceil\le2s/5`$. The cyclic gaps are at most four. The inequality is direct for $`s=4`$ and follows from $`(s+3)/4\le2s/5`$ for $`s\ge5`$. In each case the surviving paths have at most three vertices. The entire selection costs at most $`2e(F)/5`$. The incident-edge coloring therefore gives the lower bound $`\lceil5t/2\rceil`$. For the upper bound use $`\lfloor t/2\rfloor`$ disjoint five-cycles and, for odd $`t`$, an additional $`P_4`$. Each five-cycle without a blue $`P_4`$ contributes two disjoint red edges. This gives $`\hat r_\infty(P_4)=5/6`$. For $`T_1=P_3`$, simply delete vertices of current degree at least two until only a matching and isolates remain. The same coloring and disjoint copies give $`2t`$.

## Scope of the review

The search on 26 December 2026 included the original papers, the thesis and seminar, citation and title searches, public problem and formalization records, and searches under double star, broom, subdivided star, fork and chair. A connected host is a separate restriction. A result for two star forests, such as <https://arxiv.org/abs/2610.25958>, does not apply to the connected nonstar $`T_d`$. The Erdős–Faudree question treated in <https://arxiv.org/abs/1702.01299> concerns complete graphs. Citation coverage was incomplete. We found no verified earlier statement covering the uniform range, subject in particular to the unresolved journal comparison above.

Separate OpenAI Codex reviews examined the deletion argument, the source conventions and the earlier results. The domination theorem was used as a published input. The checks are mathematical readings, without external refereeing. The [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-subdivided-stars/FORMALIZATION.md) is unconditional for $`d\ge5`$. The cases $`d=3,4`$ use the published theorem as a hypothesis.
