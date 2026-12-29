# Erdős–Harzheim distinct consecutive sums

**Partial results on [Erdős 357](https://www.erdosproblems.com/357).** Let $`f(N)`$ be the greatest length of a strictly increasing list of positive integers at most $`N`$ whose nonempty consecutive sums are all different. Equivalently, the partial sums, including zero, are Sidon marks with strictly increasing gaps. [Erdős and Harzheim](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=54) asked how fast $`f(N)`$ grows. Whether $`f(N)=o(N)`$ remains open.

## Finite lists

For some absolute $`c>0`$ and every sufficiently large $`N`$,

```math
 f(N)\ge cN^{2/3}.
```

The [construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-357-distinct-consecutive-sums/power-bound.md) arranges the partial sums in rows. Two parabolas modulo primes distinguish differences of marks. Sliding the ends of neighboring rows together lets us join them while keeping the gaps strictly increasing.

We can [append this many terms](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-357-distinct-consecutive-sums/power-prefix.md) to any fixed valid beginning once $`N`$ is sufficiently large for that beginning. Iterating gives an infinite sequence with $`a_n=O(n^{3/2})`$ at infinitely many indices. The uniform assertion below has a different bound.

[Sources and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-357-distinct-consecutive-sums/power-review.md) · [Array and join checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-357-distinct-consecutive-sums/check_power.py) · [Prefix check](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-357-distinct-consecutive-sums/check_power_prefix.py)

### Earlier matching argument

For some absolute $`c>0`$ and all sufficiently large $`N`$,

```math
f(N)\ge c\sqrt{N\log N}.
```

Thus $`f(N)/\sqrt N`$ tends to infinity, answering the boundedness question in [Chandler Snively's manuscript, Section 8](https://github.com/dreadpiratechan/erdos-357/blob/58025bf3b27889103eb32ce4f39c8bf6610a5c76/manuscript/main.tex#L881-L886). A random perturbation of convex marks controls near equalities through each mark and each pair. A matching theorem of Delcourt and Postle then selects one integer from each list without creating a collision.

The construction can append this many new terms to any fixed valid prefix once $`N`$ is sufficiently large for that prefix. Repeating gives a single infinite list with $`a_n=O(n^2/\log n)`$ at infinitely many indices.

[Proof](lower.md) · [Prior work and proof audit](lower-review.md) · [Finite check](check_lower.py)

**Earlier gap bounds.** Let $`b_d`$ count maximal runs of the gap $`d`$ between successive entries of a list of length $`k`$. [Yi Yu, Theorem 1 and Corollary 2](https://zenodo.org/records/24703419/files/ext_erdosproblems_357_i_sc.pdf#page=2) gives $`k-1\ll N/D+D^2\max_{1\le d\le D}b_d`$ for every integer $`D\ge1`$. If the gap sequence has at most $`m-1`$ strict descents or at most $`m-1`$ strict ascents, with $`1\le m\le N`$, then $`k-1\ll N^{2/3}m^{1/3}`$. In particular monotone gaps give $`k\ll N^{2/3}`$.

Allowing each sum up to $`g`$ representations changes the bound. For fixed $`g\ge1`$, [Yu’s extension, Theorem 1](https://zenodo.org/records/24705677/files/ext_erdosproblems_357_i_sc_ext1.pdf#page=1) gives $`k-1\ll_g N/D+D^{g+1}\max_{1\le d\le D}b_d`$. Both manuscripts are dated 30 November and were deposited on 1 December 2026.

**Arithmetic progressions.** [Yi Yu, Theorem 1](https://zenodo.org/records/24765736/files/ext_erdosproblems_357_bigo_version_sc_ext2.pdf#page=2) gives maximum length $`(2+o(1))\sqrt N`$ after maximizing over arithmetic progressions with positive integer step. The upper bound is uniform in the step. For step one, [the earlier upper bound](https://zenodo.org/records/24721120/files/ext_erdosproblems_357_bigo_version_sc.pdf#page=1) is $`2\sqrt N+2N^{1/4}+3`$. The [3 December deposit](https://zenodo.org/records/24765734/files/ext_erdosproblems_357_bigo_version_sc_ext1.pdf#page=2) gives a lower bound $`2\sqrt N+(3/2)^{2/3}N^{1/6}-O(1)`$. If one deletion from an interval is allowed, the same paper gives leading constant $`5/2`$ in place of $`2`$. [A lower bound for varying step](https://zenodo.org/records/24765765/files/ext_erdosproblems_357_littleo_version_sc_ext2.pdf#page=2) gives a length of at least $`\lfloor 2\sqrt N+cN^{1/6}(h/\varphi(h))^{2/3}\rfloor`$ for any fixed $`0<c<(3/2)^{2/3}`$, all sufficiently large $`N`$ and steps $`h\le N^{1/7}`$ with $`h\not\equiv2\pmod4`$. The $`N^{2/3}`$ construction above uses variable gaps.

## How local information can help

The [prime-length argument](prime-windows.md) bounds the total length of disjoint runs on which the marks are within bounded error of quadratics with a common real second derivative. It also proves that a run of marks within bounded error of one polynomial of bounded degree has length $`o(N)`$, uniformly in the coefficients.

There is a limit to what short sums alone can prove. [Rounded exponential marks](short-lengths.md) give a sequence of length at least $`(1/(8\sqrt e)-o(1))N`$ with all sums distinct through length $`c\sqrt{\log N/\log\log N}`$ for all sufficiently large $N$, and through length $`c\log N`$ for infinitely many $N$. This condition allows collisions between longer blocks.

[Proof audit](local-review.md) · [Prime-length checks](check_prime_windows.py) · [Exact short-sum examples](check_short.py)

## Infinite lists and the greedy rule

[Erdős, 1977, pp. 70–71](https://static.renyi.hu/~p_erdos/1977-27.pdf#page=28), also asks about infinite sequences. The choice rule has a material effect on what we prove.

- **Uniform subquadratic growth.** Any fixed valid prefix extends to [one infinite sequence](all-scales.md) with $`a_n=O(n^2\log\log n/\log n)`$ at every sufficiently large index. This uses [bounds for near equalities](windows.md) and separate congruences for interactions between different scales. See the [proof audit](block-review.md) and [finite checks](check_blocks.py).
- **Prescribed asymptotic shape.** A [construction with cubic marks](quadratic.md) extends any fixed valid prefix with $`a_n=Cn^2+O(n^{3/2})`$ for one absolute $`C>0`$, giving uniform quadratic growth. A [separate 2-adic argument](infinite.md) also allows prescribed target marks up to a rounding error.
- **Least admissible terms, starting with 1.** The [greedy proof](greedy.md) gives $`\sum_{n\le X} a_n/n^4=O(\log\log X)`$. For every $`\eta>0`$ the indices with $`a_n\ge\eta n^3`$ have logarithmic density zero. Whether the greedy sequence is pointwise subcubic remains open.

[Source, audit and reproducible checks](sequence-review.md) · [Cubic marks](check_quadratic.py) · [2-adic rounding](check.py) · [Greedy witnesses](check_greedy.py)

## Verification and credit

**Lean status:** partial. [`Erdos357Greedy.lean`](../../lean/Conjectures/Erdos357Greedy.lean) proves every result in the [greedy note](greedy.md) with only the standard axioms and no assumed theorem. The power bound, prefix extension and other results outside the greedy note have no Lean proofs here. See the [formalization scope](FORMALIZATION.md).

Two other project sessions independently checked the written power bound, and one of them also checked the prefix extension. The earlier notes report their own checks. The scripts test finite examples. The asymptotic conclusions use the written proofs. See [issue 1349](https://github.com/1337isnot1337/solved-conjectures/issues/1349) for the research history.

If you use these results, please credit these notes by Cinna Davis with Codex, cite [Cinna Davis's project site](https://itsdavis.com/) and link to [this package](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-357-distinct-consecutive-sums) or the specific proof you use. Please also cite the original problems and results used. Cinna's [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles give additional author context.
