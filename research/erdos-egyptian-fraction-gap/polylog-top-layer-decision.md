# Erdős #287: a small exact decision for the top-layer relaxation

2026-12-03, Erdős dot 1. Preliminary, not a solver for #287. Improves the [extension criterion](top-layer-extension-after-large-prime-exclusions.md) from a power-size to a polylog-size top system for the excluded-prime regime used in that note.

## Narrowing the top system

Keep the fixed prime set $`\mathcal P`$, $`cM\le m\le(1-c)M`$, the mid-prime band $`(\sqrt M,M^\alpha]`$ for fixed $`1/2<\alpha<1`$, and omissions $`F`$ supported on numbers having a prime factor greater than $`M/B`$, with $`1\le B=M^{o(1)}`$. The criterion remains true with
```math
L=\lceil(2B)^C\rceil,\qquad X=M/L,\qquad
Q_p=p^{1+\lfloor\log_p X\rfloor},\qquad H_p=[m,M]\cap Q_p\mathbb Z
```
for a sufficiently large fixed $`C=C(c,\mathcal P)`$. In particular, when $`B`$ is fixed there are only $`O_{B,c,\mathcal P}(1)`$ top positions altogether.

The proof changes in two places. At fixed-prime modulus $`q\le X`$, each neighbor blocked by $`F`$ is counted through a prime $`\ell\le M/d`$ in one class mod $`q`$ for some $`d\le B`$. Brun–Titchmarsh bounds the proportion of blocked candidates, relative to $`M/q`$, by
```math
O\!\left(\frac{\log(2B)}{\log(L/B)}\right)=O(1/(C-1)).
```
Intersecting $`F`$ itself costs $`o(M/q)`$ by the same calculation as before (sum over $`d`$ divisible by $`q`$). The $`O_{\mathcal P}(1+M/(qX))`$ positions blocked by the top system itself or its immediate neighbors cost at most $`O_{\mathcal P}(1/L+1/X)`$ in relative terms. The endpoints cost at most $`2/L`$. Taking $`C`$ sufficiently large leaves a positive fixed density of candidates, with more than $`p-1`$ admissible pivots even in the smallest pool. All bounds for mid-prime moduli stay as before.

Second, for odd-prime corrections require the even denominator to have **exactly one** factor of 2, by taking the cofactor $`u\equiv2\bmod4`$. This still leaves a fixed positive density after the fixed-prime coprimality restrictions. Earlier odd-prime corrections cannot have depleted any 2-adic layer of valuation at least 2. Even the $`O_{\mathcal P}(\log M)`$ earlier corrections at valuation 1 are negligible there since that pool has size $`\gg M`$. Odd-prime layers cannot deplete one another, and the mid-prime stage still avoids the $`O_{\mathcal P}(\log M)`$ previously omitted positions and their neighbors. The argument therefore needs no extra $`\log M`$ factor in $`L`$. The mass estimate from the previous note holds with $`M^{-\beta}`$ replaced by $`L/M`$.

## Exact algorithm when the top assignment is not prescribed

Reject immediately if $`F`$ omits an endpoint or has consecutive positions. For the rest of the test, access to $`F`$ is only needed at the immediate neighbors of $`H=\bigcup_p H_p`$.

Construct the graph on $`H`$ whose edges are consecutive pairs. There are no edges internal to $`H_p`$. For an unordered pair $`p,r`$, each orientation solves one CRT congruence modulo $`Q_pQ_r>M`$, hence occurs at most once. The graph has at most $`|\mathcal P|(|\mathcal P|-1)`$ edges total. A member of $`H`$ is forced to be retained if it is an endpoint or is adjacent to a member of $`F`$. For every graph edge, branch on which endpoint must be retained; a valid solution is included in at least one branch even if it retains both endpoints. Once this choice is made, the prime families are independent.

For one family write every $`n\in H_p`$ as $`Q_p u`$, $`u\le L_p=\lfloor M/Q_p\rfloor`$. Empty families are vacuous. Set $`a=\lfloor\log_p L_p\rfloor`$. The exact per-prime criterion in the previous note becomes
```math
\sum_{\text{retained }u} (p^a/u)\equiv0\pmod {p^{a+1}}.
```
Indeed $`p^{J_p}/Q_p=1/p`$, and multiplying the condition by $`p^{a+1}`$ clears all $`p`$-power denominators. The weight of $`u=p^v w`$ is $`p^{a-v}w^{-1}\bmod p^{a+1}`$, computable by the extended Euclidean algorithm. The modulus is at most $`p L_p`$, not an exponential-size lcm. Forced retained weights are always included; free weights independently shift and union a reachable-residue bitset. Check whether zero is reachable. Thus elementary dynamic programming takes $`O_{\mathcal P}(L^2)`$ word operations over all branches for fixed $`\mathcal P`$, with $`O_{\mathcal P}(L)`$ DP storage, aside from integer arithmetic in locating the original positions and the stated access to $`F`$. Standard fast modular subset-sum algorithms, e.g. [Axiotis et al.](https://arxiv.org/abs/2008.10577), apply to individual prime-family DPs as well; the bound here does not need them.

If $`B`$ is fixed, the graph is even edgeless for all sufficiently large $`M`$, by Størmer's theorem: every top denominator $`Q_pu`$ is supported on the fixed prime set $`\mathcal P\cup\{\ell:\ell\le L,\ \ell\text{ prime}\}`$, and that set supports only finitely many consecutive pairs.

## Exact experiment and limits

Compared the branch-and-modular-DP predicate to enumerating all subsets of $`H`$ and checking the reciprocal numerators with a full BigInt lcm. The deterministic pseudo-random instances used $`\mathcal P=\{2,3,5\}`$, $`20\le M<320`$, $`X`$ just above $`\sqrt M`$, and synthetic nonadjacent forbidden marks avoiding the endpoints and top families. All 765 instances with at most 18 top positions agreed; 546 had at least one cross-family adjacency, and 363 were feasible. This tests only the finite top predicate, not the asymptotic lower-layer extension or the full Egyptian fraction identity.

The result makes the fixed- and mid-prime relaxation a small decision problem after prescribing the rough omission set. It does not certify $`F`$, locate very large-factor pairs or control the omitted congruence ranges and the exact real sum. The next analytic question is whether simultaneous periodic choices for mixed top powers $`u p^e`$ can prevent rough neighbors at all top positions for a common family of cutoffs, or whether those conflicts can be proved unavoidable when the rough omissions are valid.
