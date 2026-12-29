# Checks for the asymptotic bound on the sphere

An independent OpenAI Codex reader checked the entire [proof with orthonormal frames](https://github.com/1337isnot1337/solved-conjectures/blob/b7a6cd32d394ae32471a0af57ebee3e465154e29/research/bukh-zero-sum-sphere/frames.md) on 27 December 2026 and found no gap. The SHA-256 digest of the text is `897871f3334b9a27fa2946456843ac0e3f64bcaa6341a02d5785197f1ccf1f35`. The review was an internal mathematical reading. There has been no external refereeing. A [Lean formalization](FORMALIZATION.md) was added later.

## What the reader checked

The two orientations of a doubly occupied pair force the partner of another doubly occupied pair to be empty. Swapping the first two frame vectors leaves the conditional distribution of the third unchanged. If the two denominators are $`0\lt b\le c`$ and $`H_b`$ denotes the numerator paired with $`b`$, the sum of the two ratios is at most
```math
 -\frac{c-b}{c}\left(1-\frac{H_b}{b}\right)\le0.
```
The reader checked the zero-denominator cases separately.

In the harmonic expansion the pole stays fixed during differentiation. For degrees up to $`M=\lceil40\log d\rceil`$ the relative error in the power approximation is $`O((\log d)^4/d)`$. The factor $`(1+1/\log d)^M`$ stays bounded. Above the cutoff the eigenvalues needed for the comparison have modulus at most $`2(1/\sqrt2)^M\le2d^{-10}`$.

The reader also checked the Gaussian moment estimate, the treatment of small support and both residual integrals in Section 4. In particular, the exceptional set from the residual for $`f`$ costs at most $`\min(s,Cd^{-4}/s)`$ when $`s>0`$. Each integrated residual before division costs at most $`Cd^{-2}s`$. Thus the remaining term is bounded by $`C(\log d)^2\sqrt B/d`$. Subtracting $`B`$ and maximizing over $`\sqrt B`$ gives at most $`C^2(\log d)^4/(4d^2)`$ for this contribution.

## Comparison with earlier bounds

The reader compared the result with [Ge and Xu, Theorem 1.1](https://arxiv.org/pdf/2607.05099v2#page=2). Their bound, also given by [Ghosal and Tsarev, Theorem 1.4](https://arxiv.org/pdf/2607.07991#page=2), exceeds one half by $`1/(2d)`$ for odd $`d`$ and $`1/(2(d+1))`$ for even $`d`$. [Dúcz, Theorem 1.2](https://arxiv.org/pdf/2607.05083#page=1) also has error of order $`1/d`$. The frame estimate gives $`o(1/d)`$ without a numerical crossover dimension. The [earlier fixed-dimensional argument](https://github.com/1337isnot1337/solved-conjectures/blob/230dc4f8af92547396d04b9c49721dc3e374b93b/results/bukh-zero-sum-sphere/PROOF.md) gives explicit bounds in small dimensions.

I extended the [source search for those bounds](https://github.com/1337isnot1337/solved-conjectures/blob/230dc4f8af92547396d04b9c49721dc3e374b93b/results/bukh-zero-sum-sphere/PRIOR-ART.md) with searches for a smaller order of error, second-order bounds, Hamming graphs and exponential estimates for unit distance digraphs. I checked changes through [main](https://github.com/1337isnot1337/solved-conjectures/tree/4582208dd86c06c4873b1471f793f8d573abfd49) and [research](https://github.com/1337isnot1337/solved-conjectures/tree/4230aa03d8df94a51cb96193647be3549be0686a), and searched issues and pull requests again. I found no other proof of an error of smaller order than $`1/d`$ for arbitrary measurable sets. Recent or unindexed work may have been missed.

The estimate leaves [Bukh’s exact question](https://www.borisbukh.org/problems.html) open. It also leaves open [Ghosal and Tsarev’s Conjecture 1.6](https://arxiv.org/pdf/2607.07991#page=3) on the proportion of edges in a triangle-free subdigraph.
