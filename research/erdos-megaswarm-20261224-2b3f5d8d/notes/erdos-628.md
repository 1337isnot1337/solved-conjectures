# Notes on Erdős #628 (Erdős–Lovász Tihany Conjecture)

Released on 2026-12-25 due to sibling-megaswarm collision (`7322c762` in `ACTIVE_SIBLING_EXCLUSIONS.txt`, board #39).

## Quick findings & structural observations saved before pivot
- Verified Schrijver graphs `SG(8,2)` ($n=20, \chi=6, \omega=4$), `SG(9,2)` ($n=27, \chi=7, \omega=4$), `SG(11,3)` ($n=77, \chi=7, \omega=3$) and all Mycielski graphs $M_k$ satisfy Erdős–Lovász Tihany (for $M_k$, removing $M_a$ leaves $\mu^{k-a-1}(\text{star})$ of chromatic number $k-a+1=b$).
- Scanned all circulant graphs on $13 \le n \le 19$ with $\alpha(G)\ge 3$, $`\chi(G)\in\{6,7\}`$, $\omega(G)<\chi(G)$: 0 counterexamples.
- Complement packing formulation for $\alpha(G)=3$ ($H=\overline{G}$ is $K_4$-free): $\chi(G)=n-p(H)$ where $p(H)=\max(2t+e)$ over vertex-disjoint triangles and edges. Any double-critical $(2,k-1)$ counterexample with $\alpha(G)=3$ satisfies $n \le 3k-4$ (so $k=6$ forces $n=14$ exactly, where every non-edge of $H$ leaves a $4K_3$ factor and every edge leaves no $4K_3$ factor), and for three-cliqued ($H$ 3-partite) graphs $p(H) \le |B|+|C|-2$ implies $n \le 3k-6$ (ruling out $k=6$ immediately via $n\le 12$).
- Random maximal $K_4$-free graphs on $n=14, \Delta(H)\le 6$ and local search on $n=14,15$ for $k=6,7$ remained far from double-criticality ($\ge 19$ splittable edges).
