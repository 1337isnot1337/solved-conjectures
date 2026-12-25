# Erdős #644 — Exploratory Notes & Release Record

- **Status**: Released on 2026-12-24 due to sibling megaswarm collision (`7322c762` in `ACTIVE_SIBLING_EXCLUSIONS.txt`, per board `#39`) and heavy recent barrier landscape.
- **Exact statement** (https://www.erdosproblems.com/644):
  Let $f(k,r)$ be minimal such that if $A_1,A_2,\ldots$ is a family of sets, all of size $k$, such that for every collection of $r$ of the $A_i$'s there is some pair $`\{x,y\}`$ which intersects all of the $A_j$, then there is some set of size $f(k,r)$ which intersects all of the sets $A_i$. Is it true that $f(k,7)=(1+o(1))\frac{3}{4}k$? Is it true that for any $r\geq 3$ there exists some constant $c_r$ such that $f(k,r)=(1+o(1))c_r k$?

## Key Findings & Obstacles Recorded
1. **Complete-hypergraph duality**: For $\mathcal{H}=\binom{[N]}{k}$, property $(r,2)$ holds iff no $r$ complements of size $N-k$ cover all pairs of $K_N$, whose asymptotic threshold is $`\alpha^*(r) = 1/\max\{\tau^*(\mathcal{I}) : \mathcal{I}\subseteq 2^{[r]}\text{ intersecting}\}`$. For $r=3,4,5,6,7$ this yields $`\alpha^* = 2/3, 3/5, 5/9, 1/2, 3/7`$ and $`\alpha^*/(1-\alpha^*) = 2, 3/2, 5/4, 1, 3/4`$ (attained at $r=7$ by the Fano plane; easy 3-line proof that $`\max\tau^*(\mathcal{I})=7/3`$ on $[7]$).
2. **Multi-blob scan for $r=7$**: Exhaustive grid scans of 2-blob (2 types) and 3-blob cyclic symmetric constructions yielded no configuration beating $\tau/k = 3/4$ under property $(7,2)$.
3. **Small-$`k`$ checks ($k=4, N=8$)**: $S(3,4,8)$ (affine planes of $`\mathrm{AG}(3,2)`$) has $\tau=4$ and satisfies $\tau_5\le 2$, failing at $r=6$. Randomized greedy covers of $\binom{[8]}{3}$ by $4$-sets avoiding $7$-covers of $K_8$ stalled at $\ge 8$ uncovered triples.
4. **Blowup obstruction for Question 2 (existence of $c_r = \lim f(k,r)/k$)**: Naive vertex blowups $v\mapsto B_v$, disjoint-copy unions, and dual Cartesian products fail to simultaneously scale $k\mapsto mk$ and $\tau\mapsto m\tau$ while preserving $\tau_r\le 2$ whenever $\ge 3$ edges share a transversal vertex.
5. **Known 2026 barriers**: Zenodo `10.5281/zenodo.25449552` (Dec 20, 2026) proves $f(k,7)\le\lceil 37k/44\rceil$; Zenodo `10.5281/zenodo.25560268` (Dec 23, 2026) proves an exact local-LP barrier at $115/137\approx 0.8394 > 3/4$; `solved-conjectures` Issue #786 covers growing $p$ and additive-score fixed-$`7`$ models (`fixed-seven`).
