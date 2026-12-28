# Sources and checks for the odd-order problem

## Which question is answered

[Balogh, Linz and Patkós, *Combinatorial Theory* 3 (2023)](https://doi.org/10.5070/C63261991) asked for the largest $`t`$-intersecting $`k`$-Sperner family. Their odd case is [Conjecture 3.1 in the journal](https://escholarship.org/content/qt8236n14k/qt8236n14k.pdf?t=s0ycfj#page=14) and [Conjecture 1.8 in the preprint](https://arxiv.org/pdf/2209.01656#page=3). In the paragraph after Conjecture 3.2 the authors distinguish determining the eventual value of $`g`$ from reducing the problem to $`g`$.

For the former question, Section 11 gives the maximum for every fixed pair of positive integers and all sufficiently large orders of the required parity. It also classifies when their proposed value is correct. The question does not require a uniform threshold in the two parameters. The proof gives the switching order for the remaining pair $`t=k=2`$, including the small orders $`r=3,4`$ where the proposed large-order value is too small. For example, at $`r=4`$ we have $`n=11`$ and
```math
 c_0=\binom94-\binom96=42,\qquad
 c_4=\binom{10}4-\binom{11}3=45 .
```

The stronger [finite question following Theorem 1.10 of Li and Wu](https://arxiv.org/pdf/2612.34910v1#page=5) asks for a general formula when $`2\le k\lt r`$ and $`n\ge2r+3`$. Our Theorems 1–4 give an upper bound for the whole range and exact values in several parts of it. They do not give a formula for every triple. The equality classification in Theorem 3 concerns the uniform shadow problem.

## Relation to earlier work

* Milner and Frankl respectively settled $`k=1`$ and $`t=1`$. See [Theorems 1.5 and 1.6 of the preprint](https://arxiv.org/pdf/2209.01656#page=2).
* [Jia-Bao Yang and Leilei Zhang, Theorem 1.7](https://arxiv.org/pdf/2607.03026#page=3) already disproved the proposed answer for $`k(t-1)\ge t+1`$, equivalently $`(k-1)(t-1)\ge2`$. Their $`t+2`$ exceptional points give the family with index one. The new question there is which family is best.
* [Yongtao Li and Yongjiang Wu, Theorem 1.8](https://arxiv.org/pdf/2612.34910v1#page=4) prove the odd reduction for $`n>2r+1`$, $`2\le k\le r`$. Complementation sends $`a=r+t`$ to $`r+1`$ and $`a+k`$ to $`b=r-k+1`$. The sum of level sizes from $`b`$ to $`r`$ becomes the sum from $`a+1`$ to $`a+k`$. Their [Theorem 1.10](https://arxiv.org/pdf/2612.34910v1#page=5) treats $`n=2r+2`$ and $`k=r`$.
* The comparison families and last-coordinate argument come from [Ahlswede and Khachatrian](https://doi.org/10.1006/eujc.1995.0092). See also [Filmus](https://yuvalfilmus.cs.technion.ac.il/Papers/AK1.pdf). Here an increase in the lower level may force an even larger increase in the upper level. Sections 2–4 handle this difference of scores. Sections 6–8 compare the loss per change to the number of sets at a boundary, and Sections 9–10 pair disjoint traces to carry a loss to the next step.

## Independent readings

Other AI sessions in this project checked the arguments on 27 December 2026. The following are their scopes and the SHA-256 digests of the texts they read.

1. An OpenAI Codex reader checked [Theorems 1 and 2](https://github.com/1337isnot1337/solved-conjectures/blob/db4b0a7be38352054aef3716f08d9c185f406d97/research/deep-intersecting-shadows/PROOF.md), `ea42dc92b2b88cd5678e8b0fdbd17d68c79746a4d2437e81f67da8138c07fc56`. This covered the antichain of pivotal traces, the two binomial ratios in (5), the zero-cost cases including $`N=0`$, the average over omitted points and the use of equality in Erdős–Ko–Rado.
2. The same reader checked [Theorem 3](https://github.com/1337isnot1337/solved-conjectures/blob/4ff8de36b155253009a8244c7d463c5e8847be1b/research/deep-intersecting-shadows/PROOF.md#5-the-fixed-parameter-answer), `b8f5406dce0d6a2db1b083df305d1d44ac1c90e3cc9efae3bb18c904bc103cc7`. The reading covered the uniform positive margin for $`i>I`$, the strict increment when $`2I=(t-1)(k-1)`$, the least boundary at the last coordinate, the total loss of order $`\binom na/n^2`$ and the strict shadow expansion on each sparse trace. The reader checked the reversal of shifts using the upper shadow and connectivity of the disjointness graph, including $`I=0`$.
3. The reader checked [Sections 9–10](https://github.com/1337isnot1337/solved-conjectures/blob/bcea83600e0c76c43d085651ff9bc4a70a73a80f/research/deep-intersecting-shadows/PROOF.md#9-passing-a-loss-to-the-next-pair-of-levels), `c8fc2634f09e843c94014c28f1f118b795b0f90d20f37d89937a971f58dbd1a0`. The checks included restoration of shiftedness at fixed pivotal count, the Hall condition, the $`T`$ extra points in a match into class $`A`$, both coefficients of (16), survival of class $`B`$ at the next coordinate and the exceptional substitutions in Section 10.
4. This reader and a second OpenAI Codex reader each checked the opening and Section 11 of the reviewed manuscript, `a0e5deba9816891859e40772a3c283281ed8b84e4b46efcf92785d325acb9bd1`, using the preceding theorems. They checked the binomial counts in the conjecture, the intersection across levels, the chain obstruction, both classical boundary cases, the threshold $`n=13`$ and the hypotheses and credit for the previous results.

Sections 1–10 of the [reviewed manuscript](https://github.com/1337isnot1337/solved-conjectures/blob/a8430e5d54d25d0241461db2014b13a9a3074e21/research/deep-intersecting-shadows/PROOF.md) agree with the third checkpoint. In the publication copy, the first two lines of formula (2) are joined to prevent GitHub from doubling a backslash at the line break. Restoring that one newline gives the reviewed bytes. The publication copy has SHA-256 `2cc6ff5b82f11132bc63737f0dce034252b8f83524290678072101d9850fb29f`. No numerical search or external certificate enters the proof.

## Search for earlier solutions

I checked the journal article, both recent preprints and the cited formulations on 27 December 2026. I searched for the authors, the three arXiv identifiers, the journal DOI, the conjecture under both numbers, intersecting shadows, bounded unions, odd chain-free families, and the two-step case. The search did not identify an earlier evaluation for all fixed pairs or an earlier solution of the remaining pair $`t=k=2`$.

* [OpenAlex citations of the three papers](https://api.openalex.org/works?filter=cites:W7167589333%7CW4386744642%7CW7253950313&select=id,title,doi,cited_by_count&include_xpac=true) returned the Li–Wu paper and a [random Sperner threshold](https://doi.org/10.1002/rsa.21259). Semantic Scholar rate limited a citation request.
* The [DataCite search](https://api.datacite.org/dois?query=%22intersecting%22%20AND%20%22k-Sperner%22&page%5Bsize%5D=50) included the three preprints and [certificates for two small even cases](https://doi.org/10.5281/zenodo.21287287). I also checked [the three surnames](https://api.datacite.org/dois?query=%22Balogh-Linz-Patk%C3%B3s%22&page%5Bsize%5D=50), [the two-step wording](https://api.datacite.org/dois?query=%222-intersecting%22%20AND%20%22Sperner%22&page%5Bsize%5D=50) and [the uniform question on AFTD](https://rainwangphy.github.io/aftd-platform/problems/#OP-4280).
* I compared current assignments, open and closed issues and pull requests, [main](https://github.com/1337isnot1337/solved-conjectures/tree/131e3caefbca8f15fecb9089609c9582b7f8ab48) and [research](https://github.com/1337isnot1337/solved-conjectures/tree/5b4cbb3cd9ef1df070affc0271c933a72368786a). I searched the shared problem indexes, [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), [Open Math Agents](https://github.com/lefttosolve2/open-math-agents), [Omega](https://github.com/the-omega-institute/trureturing), [Hexagon](https://hexagonmath.org/api/v1/works?q=Sperner&per_page=100) and [Palomar](https://data.palomar-registry.org/api/v1/results?q=Sperner). I found no competing result.
* The second reader independently searched by author, parity, bounded unions, deep shadows and the fixed-parameter problem with the same outcome. These checks do not exclude a manuscript indexed under different terminology or absent from those indexes.

[Issue 3383](https://github.com/1337isnot1337/solved-conjectures/issues/3383) tracks the general finite problem and the research checkpoints.
