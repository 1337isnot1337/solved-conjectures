# Growth of the Schur numbers

**Erdős problem 483 remains open.** Write $S(k)$ for the largest $N$ such that $[1,N]$ has a partition into $k$ sum-free sets. Repeated summands are allowed. The forcing threshold is $f(k)=S(k)+1$. The question is whether some absolute $C$ satisfies $f(k)<C^k$ for every positive integer $k$. Equivalently, is the minimum number of colours at least a constant times $\log N$ for large $N$? The original 1961 account also asks about convergence of the roots. The classical composition bound gives existence of the growth rate in the extended reals, so its finiteness is the issue. [1961 original, item 20](https://users.renyi.hu/~p_erdos/1961-22.pdf#page=13) · [1965 original, p. 188](https://users.renyi.hu/~p_erdos/1965-02.pdf#page=8) · [Erdős Problems](https://www.erdosproblems.com/483) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1210)

The [campaign handoff](handoff.md) records the last stability estimate, the extension criterion and the remaining gap.

The [finite abelian transfer theorem](finite-abelian-transfer.md) identifies the interval growth rate exactly with the supremum of group order to the reciprocal of the minimum colour count. It also shows that a linear lower bound on the colour count for cyclic groups of order $2^m$, in the exponent $m$, would prove the full conjecture. The [dyadic lift test](dyadic-lifts.md) describes exactly which unordered colour choices on opposite points extend through one quotient. The [multiplier theorem](dyadic-multipliers.md) gives the sharp lower bound of $m$ colours when multiplication by five permutes the classes, and a linear bound under separate permutations on individual branches. A [prescribed-difference estimate for geometric progressions](geometric-runs.md) quantifies how many prediction errors are necessary when the number of dyadic levels per colour grows. In particular a sublinear-colour construction in binary projective spaces would disprove #483 on the integers. A [binary recursion using partial additive maps](binary-compression.md) has sharp dimension gains for one and two additional colours. The [zero-error code formulation](additive-codes.md) gives an exact additive-capacity criterion, a prime cyclic separation for ordinary codes and a binary transfer for codes with small doubling.

The [word-palette construction](word-palettes.md) retains the triangle-Ramsey growth rate with linear block indices at every stage. It bounds the probability of recovering the palette difference from a small-doubling labelling. The [endpoint rank bound](palette-rank.md) shows that single-colour witnesses on these indices require unbounded polynomial degree in almost every palette.

The [coset-list bound](coset-lists.md) excludes unbounded binary dimension per colour if every layer of each class lies in a bounded list of parallel cosets with direction avoiding the earlier class, even with a bounded number of completely unrestricted colours. The bound charges logarithmically for each list. The four-dimensional example shows where one coset fails.

## Distance graphs and what they can certify

For a colour class $A_i$, join $x,y$ in $V=[0,N]$ when their positive distance belongs to $A_i$. Write $G_i$ for this graph. A triangle would have side lengths $a,b,a+b$ in one class. Each pair of different vertices is joined in exactly one $G_i$. If $X_i$ is an independent set in $G_i$ for each $i$, their intersection therefore has size at most one.

Let $\chi_f(G)$ denote the fractional chromatic number. Normalizing a fractional colouring gives a random independent set which contains each vertex with probability at least $1/\chi_f(G)$. Sampling these sets independently across the colours and taking the expected size of their intersection proves

```math
N+1 \le \prod_{i=1}^k \chi_f(G_i).
```

A uniform exponential upper bound on that product would suffice. The next theorem rules out this route even for complete interval partitions with a logarithmic number of colours.

**Theorem.** For every fixed $0<\varepsilon<1$ there are arbitrarily large $N$ and Schur-free partitions of $[1,N]$ with $k=\Theta_\varepsilon(\log N)$ colours such that at least $(1-\varepsilon)k$ of their distance graphs have independence number at most $(N+1)N^{-\eta}$ for an absolute $\eta>0$. In particular their product of fractional chromatic numbers is at least $\exp(c_\varepsilon(\log N)^2)$ for some $c_\varepsilon>0$.

**Proof.** Let $t$ tend to infinity. There is a triangle-free graph $H$ on between $t/2$ and $t$ vertices with independence number at most $\lceil t^{4/5}\rceil$. Indeed, in the random graph on $t$ vertices with edge probability $t^{-3/4}$ the expected number of triangles is $O(t^{3/4})$. With probability tending to one there are fewer than $t/2$ triangles. The expected number of independent $s$-sets, with $s=\lceil t^{4/5}\rceil$, is at most

```math
\binom{t}{s}\exp\bigl(-t^{-3/4}s(s-1)/2\bigr)=o(1).
```

Delete one vertex from each surviving triangle. Label the remaining vertices by distinct indices in $[1,t]$.

Put $b=3t^2+1$, $u_j=j+bj^2+b^2j^3$, and $M=u_t$. Equality of two sums of three labels, with repetitions allowed, forces equality of the multisets of indices. Reading the first two base-$`b`$ digits gives the first and second power sums without carries. The remaining coefficient gives the third power sum. Newton's identities determine the multiset.

Let $D$ be the positive differences $u_j-u_i$ for edges $ij$ of $H$ with $i<j$. If two members of $D$ summed to a third, orient the first two edges from low to high label and the third from high to low. Telescoping gives equality of two sums of three labels. Multiset uniqueness makes this three-edge directed multigraph balanced at every vertex. With no loops it must be a directed triangle: every directed cycle has at least two edges and a two-cycle would leave one unbalanced edge. Its edges would form a triangle of $H$. Hence $D$ is sum-free, including equal summands.

Take $m=\lceil L\log t\rceil$ with a constant $L$ to be fixed, and let $d_i=mM+i$ for $1\le i\le m$. The sets $d_iD$ are pairwise disjoint. For different $i,j$ the gcd of the two dilations divides $|i-j|$ and is less than $m$, so $d_i/\gcd(d_i,d_j)>M$. Equality $d_i a=d_j b'$ with $a,b'\in D$ would force this quotient to divide $b'\le M$.

Set $N=d_mM$. Give each of the $m$ sets $d_iD$ its own colour. Partition the remaining integers by their exact exponent of 2, using fresh colours. Each such class is sum-free because the sum of two integers of valuation $h$ has valuation at least $h+1$. This uses at most $1+\lfloor\log_2 N\rfloor$ additional colours. Since $M=\Theta(t^7)$ and $N=\Theta_L(t^{14}\log t)$, taking $L$ sufficiently large in terms of $\varepsilon$ gives $m\ge(1-\varepsilon)k$. Also $m\le k\le m+1+\log_2 N$, which gives the stated logarithmic order.

Fix one of the first $m$ colours and an independent set $X\subseteq[0,N]$ in its distance graph. For each integer shift $h$, the vertices $j$ of $H$ such that $h+d_i u_j\in X$ form an independent set of $H$. Summing over $-d_i M\le h\le N$ counts each pair in $X\times V(H)$ exactly once. Hence

```math
|X|\,|V(H)| \le (N+d_i M+1)\,\alpha(H) \le 2(N+1)\,\alpha(H).
```

This gives $|X|/(N+1)=O(t^{-1/5})$. For example $\eta=1/100$ works for all sufficiently large $t$ at every fixed $L$. The elementary bound $\chi_f(G_i)\ge (N+1)/\alpha(G_i)$ gives the claimed product bound. This proves the theorem.

The construction leaves a small set of additional colours. An adaptive proof could exploit one of these colours before inspecting the others. The theorem also leaves open what happens in partitions attaining $S(k)$. A full answer requires either a common-domain argument controlling the whole partition or a family with unbounded $\log N/k$.

The [every-colour reduction](every-colour.md) strengthens the construction to all colours and preserves the original growth rate. The [uniform progression result](subexponential-steps.md) allows any prescribed subexponential step bound and identifies an upper-bound route with exceptional distances.

The [arbitrary-block palette bound](arbitrary-palette-blocks.md) treats the opposite direction. It excludes a direct transfer of the superexponential triangle-Ramsey construction to interval distance colourings, and gives a linear bound for a single stage on prime cyclic groups. A separate [entropy argument](dominant-colour-transfer.md) excludes rounding the last stage by a dominant colour at every distance, even with a polynomially sparse exceptional set.

For arbitrary prime-field colourings, a [Jacobi sum estimate](multiplicative-shifts.md) limits the number of multiplicative shifts that can nearly preserve the entire colouring. A [product-colour prediction bound](product-colour-prediction.md) shows that even the best relabelling exceeds one-third agreement on only polynomially many multipliers. It gives a communication criterion for the full problem.

## Prior-art and claim receipt, 1 December 2026

- Erdős's 1961 item 20 and the 1965 account give the forcing and inverse formulations. The live discussion has four comments and zero registered proof claims at the time of reservation. The number in OEIS A045652 uses the largest avoidable interval convention. [Discussion](https://www.erdosproblems.com/forum/thread/483) · [OEIS](https://oeis.org/A045652)
- Ageron et al. prove exponential lower bounds by template composition. Their OpenAlex record returned 20 citing works, including newer templates, the sixth Schur number, generalized equations and weak Schur numbers. Finite records and exponential lower bounds do not decide whether the unrestricted growth rate is finite. Eliahou's adaptive factorial-scale upper bound uses triangle Ramsey numbers. The Schur degree paper also studies a different recursive upper-bound conjecture. [Ageron et al.](https://arxiv.org/abs/2112.03175) · [Schur degree](https://doi.org/10.1016/j.disc.2021.112332) · [Sixth Schur number](https://arxiv.org/abs/2610.31362) · [2026 bounds and templates deposit](https://doi.org/10.5281/zenodo.24688855)
- Plasma AI treats colour elimination on arbitrary difference domains, Bohr arcs, signed cubes and difference-invariant palette rules. Its counterexamples to arbitrary-domain thinning are relevant. The theorem above concerns simultaneous independence ratios in distance graphs of a single fully coloured interval, using arbitrary fixed proportions of its colours. [Proof sketch](https://erdosproblems.ai/wiki/research/schur_number_growth/proof_sketch) · [Palette analysis](https://erdosproblems.ai/wiki/research/schur_number_growth/invariant_palette_rule)
- I searched the source and equivalent terms under Schur numbers, growth, sum-free partitions and multicolour triangle Ramsey bounds. Venues included DataCite (including Zenodo, figshare, ResearchGate and Valency), OpenAlex, arXiv, the formal-conjectures statement and PRs, Omega issues/PRs and problem files, Principia's statement and solution trees, the Lee Marshall release catalogue, Mathlib paths, personal GitHub repositories, Open Math Agents, the Justin Sun Prize, Hexagon, Palomar, OpenAI's manuscript index, aiXiv, Math Discoveries, the graph-theory-AI repositories, the open-problems catalogue and count-ex-machina. Palomar's centred sixth-number result is a conditional finite bound. Ulam's numbered PDF and the Problem A Day report returned 404. The direct Wikipedia list request returned 403; indexed pages were available. The 1965 OpenAlex title match was ambiguous, so the direct original and the identifiable modern citation trails carry the source check. This was a bounded search.
- I checked live issues, PRs, the shared screening thread, recent cross-issue comments and both branches before reservation, then verified the new issue and rechecked for competing claims. First claim 2026-12-01 21:09:52 UTC, deadline 2026-12-02 21:09:52 UTC. The triangle Ramsey result on arbitrary edge-colourings and the separately held #313 campaign are distinct from this target. No resolution of #483 was located.
