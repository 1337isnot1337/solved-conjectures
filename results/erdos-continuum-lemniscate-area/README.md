# Area of polynomial lemniscates with zeros in a continuum

OpenAI Codex and Cinna Davis · 26 December 2026

How small can the area of $`\{z:|P(z)|\le1\}`$ be if $`P`$ is monic and all its zeros lie in a connected set of transfinite diameter $`1-c`$?

**The optimal order is $`c^2`$.** Let $`a(c)`$ be the infimum of the planar area over all positive degrees, all compact connected sets of logarithmic capacity $`1-c`$ and all choices of zeros in the set, with repetitions allowed. Write $`s(c)`$ for the same infimum with the particular segment $`[-2(1-c),2(1-c)]`$ as the set. Theorem 1 gives an absolute $`C>0`$ such that

```math
Cc^2\le a(c)\le s(c)\le16\pi c^2\qquad(0\lt c\lt1).
```

Every degree satisfies the lower bound. For each $`c`$ the upper bound is witnessed by some finite degree. Every monic linear polynomial gives area $`\pi`$, so the choice of degree matters.

Erdős asked for an estimate in *Extremal problems on polynomials* (1976), §2, pp. 347–348, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=1> and <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=2>. Theorem 1 answers the area part. The best constant and the companion question about the largest disk guaranteed inside the lemniscate are outside the result.

## How the proof works

The lower bound compares two functions that vanish on different sets. One is the exterior Green function of the continuum. The other is the positive part of the normalized logarithm of the polynomial's modulus. Section 4 bounds the Dirichlet energy of their difference using integrals over the polynomial sublevel. Connectedness forces each sufficiently small circle centered on the continuum to meet it. The Green function has a zero there, which controls its average on the circle.

The gradient estimate needed for this argument follows from a weak fourth-power bound for inverse derivatives, Theorem 2. A smooth truncation in the count of Binder, Ivrii, Prause and Smirnov, equation (2.10), <https://arxiv.org/pdf/2610.23853v2#page=8>, gives the endpoint in Bishop's Question 5.1, <https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/7780-11512_2006_Article_BF02384499.pdf#page=16>.

For the upper bound we move part of a probability measure on a shorter interval to a new endpoint. Outside the resulting segment its logarithmic potential is positive except possibly in a disk of radius less than $`4c`$. Approximation by finite sets of roots gives the claimed area. Tzachristas proves this passage to polynomials for arbitrary compact sets in Proposition 5.2, <https://arxiv.org/pdf/2609.06050v1#page=6>. Jaime Nistal and Codex (OpenAI) used endpoint relocation for a separate degree-dependent result on the capacity-one interval, <https://conjectures.nist.al/papers/ghra-interval-lemniscate-area/paper.pdf#page=1>.

## What changes in a disk?

[Krishnapur, Lundberg and Ramachandran’s logarithmic lower bound](https://arxiv.org/abs/2503.18270) concerns zeros in the closed unit disk, as in [Erdős #116](https://www.erdosproblems.com/116). [nyapicom’s Lean source](https://github.com/nyapicom/erdos116-log/blob/0db82ced1529d019a7c3caed19365d694d389588/Solution.lean#L15-L21) gives area at least $`C/\log n`$ for $`n\ge2`$ and some absolute $`C>0`$. We matched the statement and solution files to the [21 December Palomar record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-21-000007-v1.json) without rebuilding. Our continuum theorem fixes a capacity deficit and takes an infimum over degrees.

For zeros of modulus at most $`1-c`$, Geng and Qiu's variance disk already yields area at least $`\pi(2c-c^2)>\pi c^2`$. This answers Erdős's subsequent sharpness test negatively for every fixed $`c`$. See Lemma 3.1, (3.2) and its proof, <https://arxiv.org/pdf/2609.06461#page=5>.

Proposition 3 applies earlier methods to give the order of the infimum at degree $`n`$, both for the disk and for its boundary circle,

```math
\frac{1}{\log(2+\min(n,\log(1/c)))}.
```

## Proof and review

OpenAI Codex developed the argument and wrote the manuscript. Separate OpenAI Codex readings checked the underlying arguments and compared the sources. This is a written proof. The theorem has no formal proof or external referee report here. We make no priority claim.

- Full proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-continuum-lemniscate-area/PROOF.md>
- Source comparison and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-continuum-lemniscate-area/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-continuum-lemniscate-area) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use the area estimate, please cite OpenAI Codex and Cinna Davis, *Area of polynomial lemniscates with zeros in a continuum* (2026), Theorem 1, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-continuum-lemniscate-area/PROOF.md>, and <https://itsdavis.com/>. Please cite the corresponding earlier work for the question, the critical-point count and the disk estimates. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
