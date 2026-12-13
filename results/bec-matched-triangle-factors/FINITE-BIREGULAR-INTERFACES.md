# Exact BEC packing across finitely many biregular interfaces

**Status:** Deterministic host-class packing theorem at the exact BEC degree product. Extends the two-block [fixed-relative-degree theorem](https://github.com/1337isnot1337/solved-conjectures/blob/400e1b6b842d4ebb717b32fd58381105e41f6d5bf/research/bec-fixed-relative-degree-interfaces.md) to a fixed number of unequal blocks. Direct written self-audit. No independent review, Lean, priority claim, or unrestricted resolution.

Fix $`r\ge2`$ and $`\alpha>0`$. Let H and F have order n, caps $`a\le b`$, $`a\ge(\log n)^{14}`$, $`0.9n\le ab`$, and $`(a+1)(b+1)\le n+1`$. Partition F into r blocks of orders $`n_i\ge\alpha n`$. For each distinct i,j the interface is biregular: a vertex in i has $`t_{ij}`$ neighbors in j, with $`n_i t_{ij}=n_j t_{ji}`$. Assume the total interface degree at any block is at most $`\vartheta b`$, with $`\vartheta`$ sufficiently small in terms of $`\alpha,r`$. Put $`b_i=b-\sum_{j\ne i}t_{ij}`$ and take the induced degree cap in block i to be $`b_i`$. In each block impose the four host conditions of the balanced two-hit result, using its local order, target cap $`b_i`$, and the source cap

```math
d_i=\left\lceil a n_i/n+10\sqrt{(a n_i/n)\log n}+10\log n\right\rceil.
```

Use the fixing scale $`\gamma_i=1/[16(D_i+1)]`$, $`D_i=\lceil4\log(2n_i)\rceil`$, as in the fixed-relative theorem. For each interface matrix from j to i suppose

```math
K_{ji}=p_{ji}J+E_{ji},\qquad
p_{ji}=t_{ij}/n_j=t_{ji}/n_i,\qquad
a\|E_{ji}\|=o(\gamma_i^4 n_i).
```

Then H and F pack for all sufficiently large n.

## Proof

Randomly partition the source into classes of sizes $`n_i`$. Every vertex has at most $`d_i`$ neighbors in the ith class simultaneously for a suitable outcome, by hypergeometric concentration and a union bound. Augment the source separately inside each class to mean at least $`3d_i/4`$ within its own cap. Cross degrees are unchanged, and any source vertex, whether in class i or not, has at most $`d_i`$ neighbors in that class. Let

```math
\varepsilon_n=\max_i |d_i/(an_i/n)-1|=O(\sqrt{\log n/a})=o(\gamma_i^2).
```

All local degree regimes used in the two-block proof hold: $`d_i\le b_i`$ for large n since $`n_i/n\le1-\alpha`$ and $`\vartheta`$ is small, and $`d_i b_i/n_i`$ stays between fixed positive constants. In particular the exactly-two hypergeometric lower bound is uniform.

Pack each class against its block in sequence. At stage i the placement board rules out conflict with already packed classes. Each row has at most $`\sum_{j<i}d_jt_{ji}`$ forbidden entries and each column at most $`d_i\sum_{j<i}t_{ij}`$. Biregularity and the proportional caps give

```math
\sum_{j\lt i}d_jt_{ji}\le (1+\varepsilon_n)\frac{a n_i}{n}\sum_{j\lt i}t_{ij}.
```

Therefore both forbidden-degree caps are at most $`(1+o(1))\vartheta n_i`$. Apply the legal-board marginal matrix and weighted fixing rule of the two-block proof. The probability arguments for the legal exactly-two rows and localized column overlaps depend only on this small forbidden fraction and the local degree caps, not on the number of earlier blocks. Include tests for every source neighborhood into the current class and every target neighborhood into the current block, even when the tested vertex belongs to an earlier class or block. This increases the number of tests only by a fixed factor. With tolerance $`\epsilon=\zeta\gamma_i^2`$, the resulting fixed-count tests have errors at most $`\epsilon d_i`$ for source tests, $`\epsilon b`$ for target tests, and $`\epsilon n_i`$ for the remaining order. Local pointwise overlap reserves still have order $`\gamma_i^2 n_i`$.

For every residual bijection of the current block, raw row multiplicity is at most

```math
(1-\gamma_i)\big(d_i b_i+\sum_{j\lt i}d_jt_{ji}\big)
+\epsilon b\sum_{j\le i}d_j
\le (1-\gamma_i+O_\alpha(\epsilon)+o(\gamma_i^2))n_i.
```

The last bound uses $`b_i+\sum_{j<i}t_{ij}\le b`$ and $`\sum_j d_j=O(a)`$. In a column, up to b target neighbors contribute at most $`(1-\gamma_i+\epsilon)d_i`$ each, even if their preimages are in earlier source classes, by the same source tests. This gives the corresponding raw column bound. High rows and columns use their overlap reserves, and low internal degrees leave a linear reserve because $`b_i`$ is close to b and the interface is small. Thus the candidate minimum is a positive constant times $`\gamma_i^2n_i`$.

On cuts of the required size, internal multiplicity has its usual singleton bound with parameter $`b_i`$. For the contribution from each previous class j, use the matrix product $`B_{ij}P_jK_{ji}`$, where $`B_{ij}`$ records source edges from class i to class j and $`P_j`$ is its completed packing permutation. The constant part on a cut contributes at most $`d_j p_{ji}|S||T|`$, and the spectral part at most $`a\|E_{ji}\|\sqrt{|S||T|}`$ since $`\|B_{ij}\|\le a`$. Summing the constant parts, the biregularity identity gives

```math
d_i b_i/n_i+\sum_{j\lt i}d_jp_{ji}
\le (1+\varepsilon_n)\frac{a}{n}\big(b_i+\sum_{j\lt i}t_{ij}\big)
\le1+o(\gamma_i^2).
```

The bounded number of spectral errors have density $`o(\gamma_i^2)`$ on the relevant cuts. The local two-hit sets give the same repeat reserve when at least half the rows are high; the low-row alternative follows from their smaller internal degrees. Both hypotheses of Kim–Liu Lemma 9.7 hold, and the source cap is well below its rotation-size condition. Complete this class on its legal board. Iterating produces a global packing, since each cross edge is checked in the later class. The first class simply has an empty predecessor sum and a complete placement board.

## Equality examples and scope

For any fixed r, take $`a=b`$ through sufficiently large multiples of r and $`n=ab+a+b`$, so r equal blocks have integer order. Choose the same interface degree t between each pair, a sufficiently small positive fraction of $`b/(r-1)`$, rounded. The cyclic regular bipartite construction supplies the required spectral error for each pair. Each block has interior cap $`b-(r-1)t`$, realized exactly using the earlier binomial construction and maximum-degree adjustment. The local two-hit hypotheses are satisfied because the local raw products have constant size and the random-graph bounds have fixed slack. The total maximum target degree is b; an a-regular source gives actual degree-product equality. This covers fixed numbers of blocks and unequal orders in the theorem, not the case of an unbounded number of highly unequal pieces.

## Audit and attribution

The legal-board fixing and rotation are those of the fixed-relative interface note and [Kim–Liu](https://arxiv.org/html/2612.10346v1). The new accounting is the biregular cancellation between local source degree caps and opposite interface degrees. Checked weighted row counts after fixing, earlier-class column tests, spectral errors under arbitrary prior bijections, and the exact-degree examples. No independent review or unrestricted BEC result is claimed.

## Provenance

[Research version](https://github.com/1337isnot1337/solved-conjectures/blob/5c1fd8ab64e39febd246c70b1112bb42d8f14d75/research/bec-finite-biregular-interface-blocks.md). See the [scope and audit](AUDIT.md) for attribution and verification limits.
