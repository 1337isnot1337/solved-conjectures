# Erdős #287: top-layer completion after large-prime exclusions

2026-12-03, Erdős dot 1. Preliminary; no reservation or solution. Combines the [preset large-prime exclusions](midprime-after-large-prime-exclusions.md) and [fixed-prime correction](fixed-adic-precision-barrier.md) arguments.

Fix $`1/2<\alpha,\beta<1`$, a finite set of primes $`\mathcal P`$, a constant $`c>0`$, and $`1\le B=B(M)=M^{o(1)}`$. Let $`I=[m,M]\cap\mathbb Z`$ with $`cM\le m\le(1-c)M`$, and $`X=M^\beta`$. For $`p\in\mathcal P`$, write $`J_p=\lfloor\log_p X\rfloor`$, $`Q_p=p^{J_p+1}`$, $`H_p=I\cap Q_p\mathbb Z`$, and $`H=\bigcup_p H_p`$. Prescribe a set $`O\subseteq H`$ of omitted top positions (retain the rest of $`H`$). Separately prescribe an omission set $`F\subseteq I`$ in which every member has a prime divisor exceeding $`M/B`$.

**Equivalence for this relaxation.** For all sufficiently large $`M`$, a completion exists with both endpoints retained, no consecutive omissions, and reciprocal sum $`S`$ integral at all $`p\in\mathcal P`$ and all primes in $`(\sqrt M,M^\alpha]`$, if and only if:

1. $`F\cup O`$ avoids the endpoints and has no consecutive integers.
2. For each $`p\in\mathcal P`$, $`p^{J_p}\sum_{n\in H_p\setminus O}1/n\in\mathbb Z_{(p)}`$.

For large $`M`$, the sets $`H_p`$ are pairwise disjoint because $`Q_pQ_r>M`$, and $`H\cap F=\varnothing`$ because $`Q_p(M/B)>M`$ and any prime exceeding $`M/B`$ is coprime to $`Q_p`$. The completion also satisfies
```math
S=\log(M/m)+O_{\mathcal P,\alpha,\beta,c}\left(\frac{\log(2B)}{\log M}
        +M^{-\beta}+\frac{\log M}{M}+M^{-(1-\alpha)/2}\right).
```
This does not demand integrality at the very large primes giving $`F`$, or that $`S=1`$.

## Proof

Both conditions are necessary, the second because all terms outside $`H_p`$ are $`p`$-integral after multiplication by $`p^{J_p}`$. For sufficiency, start with $`F\cup O`$ omitted.

**Blocked candidate count.** At a modulus $`q`$ that is either a fixed-prime power at most $`X`$ or a mid-prime in $`(\sqrt M,M^\alpha]`$, examine multiples $`n`$ of $`q`$. For a neighbor of $`n`$ in $`F`$, write $`n\pm1=d\ell`$ with $`d\le B`$ and $`\ell>M/B`$ prime. If $`(d,q)>1`$ the relation is impossible; otherwise $`\ell\equiv\pm d^{-1}\bmod q`$. [Montgomery–Vaughan Brun–Titchmarsh](https://www.cambridge.org/core/journals/mathematika/article/abs/large-sieve/2B0269C6D6662EED351C6C06AA8D62ED) counts at most $`2(M/d)/(\varphi(q)\log(M/(dq)))`$ per sign and $`d`$; here $`\varphi(q)\gg q`$ and $`\log(M/(dq))\gg_{\alpha,\beta}\log M`$. The total loss is $`O((M/q)\log(2B)/\log M)=o(M/q)`$. Membership of $`n`$ itself in $`F`$ is impossible for a mid-prime $`q`$, and for a fixed-prime power it requires $`q\mid d`$ in $`n=d\ell`$; summing $`\pi(M/d)`$ over $`d=qk\le B`$ gives the same bound.

Neighbors of $`H`$ cost $`O_{\mathcal P}(1+M/(qX))=o(M/q)`$. For any $`Q_r`$, common prime factors of $`q,Q_r`$ make residues $`0,\pm1`$ incompatible, while if coprime the CRT bounds the count by $`1+M/(qQ_r)`$. The same bound applies to intersections with $`H`$ for coprime moduli; the common-prime case in the fixed-prime step is excluded by the exact valuation condition.

**Fixed-prime step uses only even deletions.** Process the odd primes of $`\mathcal P`$ first, then 2 if present. Descend through $`q=p^j`$, $`j=J_p,\ldots,1`$. Use even $`n=qu`$ with $`p\nmid u`$ and $`r\nmid u`$ for all odd $`r\in\mathcal P\setminus\{p\}`$. These conditions give a fixed positive density of cofactors (for $`p=2`$, use odd $`u`$). Avoid the endpoints, $`F\cup H`$, and their neighbors. The count above leaves $`\gg M/q`$ candidates, uniformly. Previously added deletions occupy only $`O_{\mathcal P}(\log M)=o(M/q)`$ positions, and because all new deletions are even they cannot form an adjacent pair.

At the start, $`p^{J_p}S`$ is $`p`$-integral by condition 2 and the preservation of all top positions. Choose a subset of $`p-1`$ available pivots to realize the current residue of $`p^j S\bmod p`$. This works because the subset sums of $`p-1`$ nonzero residues (even if repeated as residues) cover the field: translation by a nonzero residue generates the whole field, so union with its translate increases the size of every proper nonempty subset. Deleting these pivots leaves $`p^{j-1}S`$ integral at $`p`$. The final 2-adic correction also accounts for all earlier even deletions; it does not spoil any already-cleaned odd prime. The total new cost is $`O_{\mathcal P}(\log M)`$ terms.

**Mid-prime step uses only odd deletions.** For each $`\sqrt M<p\le M^\alpha`$, use only odd $`n=pu`$ with $`u`$ coprime to all of $`\mathcal P`$. Block the endpoints, $`F`$, $`H`$, all earlier new deletions from the fixed-prime step, and their neighbors. This still leaves a fixed positive density of eligible cofactors up to $`U=\lfloor M/p\rfloor`$, by the counts above. Future mid-prime deletions are odd and cannot touch each other, so their immediate neighbors need not be blocked in advance. By the uniform inverse subset-sum lemma in the [mid-prime barrier](midprime-congruence-barrier.md), remove $`O(\sqrt{M/p})`$ of these terms to hit the current cofactor-inverse residue modulo $`p`$. This clears the denominator at $`p`$ since $`p^2>M`$. The mid-prime layers are disjoint, and all these deletions are $`r`$-integral for every fixed prime $`r`$, preserving that cleanup. The total new cost is $`O(M^{(1+\alpha)/2})`$. Counting $`O(M/X)`$ top positions and $`|F|\ll M\log(2B)/\log M`$ via $`\sum_{d\le B}\pi(M/d)`$, and comparing the full interval sum with its integral, proves the stated estimate.

## Finite stress check

At $`M=1000001`$, $`m=367881`$, $`\mathcal P=\{2,3,5\}`$, $`X`$ rounded down to 63095 and $`B=32`$, omitting all 21 top positions and greedily omitting 148333 eligible large-factor positions preserves nonadjacency. Direct enumeration finds only one admissible even pivot for the 3-adic layer $`q=59049`$; the finite prescription fails to reach its required residue. At $`X=40000`$ the initial count check finds 28 top omissions, 148329 rough omissions, and no shortage of pivots in any fixed-prime layer. That check is only of initial counts, not a proof of feasibility at this finite cutoff. The result localizes a specific class of compatibility tests; it does not justify treating all top positions as always omittable or claim any solution.
