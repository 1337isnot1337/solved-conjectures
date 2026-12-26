# Review of the weak Δ-system bounds

OpenAI Codex and Cinna Davis · 26 December 2026

## Reading the question

P. Erdős and E. Szemerédi, *Combinatorial properties of systems of sets*, Journal of Combinatorial Theory, Series A **24** (1978), 308–313, <https://doi.org/10.1016/0097-3165(78)90060-2>.

* Page 308 distinguishes a weak Δ-system, where all pairwise intersections have equal cardinality, from a strong one, where the intersection sets themselves coincide. A family avoiding weak triples therefore also avoids three-member sunflowers. The converse fails for the three edges of a triangle. <https://users.renyi.hu/~p_erdos/1978-08.pdf#page=1>
* Page 311 defines $`G(n,k,r)`$ with ground size $`n`$, set size $`k`$ and forbidden subfamily size $`r`$. The authors then fix the last parameter at three. The later expression $`\log n^2`$ on that page leaves the placement of the square in doubt. <https://users.renyi.hu/~p_erdos/1978-08.pdf#page=4>
* Page 312, immediately after the lemma, explicitly prints $`(\log n)^2`$. In the general question there, $`r`$ is the exponent in $`(\log n)^r`$. The authors compare the family size with $`c_r n^r`$ and ask specifically for a power greater than two by a fixed positive amount when $`r=2`$. <https://users.renyi.hu/~p_erdos/1978-08.pdf#page=5>
* P. Erdős, *Problems and results on finite and infinite combinatorial analysis II*, specifies $`\lfloor(\log n)^2\rfloor`$ and asks for more than $`n^{2+\varepsilon}`$ members avoiding a weak triple. See p. 172 at <https://users.renyi.hu/~p_erdos/1981-22.pdf#page=10> and p. 140 at <https://users.renyi.hu/~p_erdos/1982-24.pdf#page=10>.

For every fixed base $`\beta>1`$ and exponent $`r>1`$, the integer part of $`(\log_\beta n)^r`$ satisfies both growth assumptions of the theorem. With $`N=\log_2 n`$, its lower bound gives $`\log_2 G(n,k,3)/N\to\infty`$. This proves a strict inequality for each fixed power, for every sufficiently large integer $`n`$. The theorem makes no such assertion for $`r=1`$. The ground set may have unused elements.

## What earlier constructions supply

**Prefixes.** P. Erdős, E. C. Milner and R. Rado, *Intersection theorems for systems of sets (III)*, Journal of the Australian Mathematical Society **18** (1974), 22–40, <https://doi.org/10.1017/S1446788700019091>. In Theorem 4 on pp. 28–29 each word is represented by its nonempty prefixes. Two such sets intersect in the common initial segment. With alphabet size two this gives the binary paths in the 1978 lemma. See <https://users.renyi.hu/~p_erdos/1974-11.pdf#page=7> and <https://users.renyi.hu/~p_erdos/1974-11.pdf#page=8>. Erdős and Szemerédi cite this paper as reference 2 and use weighted trees on disjoint ground sets in the proof of their Theorem 1, pp. 312–313, <https://users.renyi.hu/~p_erdos/1978-08.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1978-08.pdf#page=6>.

**Overlapping labels.** V. Rödl and L. Thoma, *On the Size of Set Systems on [n] Not Containing Weak (r, Δ)-Systems*, Journal of Combinatorial Theory, Series A **80** (1997), 166–173, <https://doi.org/10.1006/jcta.1997.2795>. Their tree vertices carry sets with small pairwise intersections. See the report <https://archive.dimacs.rutgers.edu/archive/TechnicalReports/abstracts/1996/96-57.html> and A. V. Kostochka's description on p. 7 of *Extremal problems on Δ-systems*, <https://kostochk.web.illinois.edu/docs/2000/survey3.pdf#page=7>.

The parameter comparison here uses the report, pp. 4–5, <https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/1996/96-57.ps.gz>. Denote tree height by $`h`$, label size by $`m`$ and the bound on two labels' overlap by $`\ell`$. Their sufficient inequality (15) uses $`m>(h+1)^2\ell`$. A path union has size at least

```math
(h+1)m-\binom{h+1}{2}\ell.
```

For $`\ell\ge1`$ this is of order at least $`h^3`$. A binary tree with more than $`n^{2+c}`$ leaves needs $`h>(2+c)\log_2 n`$, so this guarantee already puts the sets above the required squared logarithm. For $`\ell=0`$ even the leaf labels alone would need more than $`n`$ points. This comparison concerns the sufficient parameters of that proof. It places no limit on modifications of the method.

**Random prefixes.** A. V. Kostochka and V. Rödl, *On Large Systems of Sets with No Large Weak Δ-subsystems*, Combinatorica **18** (1998), 235–240, <https://doi.org/10.1007/PL00009819>. They assign random subsets to binary prefixes in disjoint levels and control the sum of overlaps from the first differing position onward. See §3, pp. 236–238, <https://kostochk.web.illinois.edu/docs/2000/comb1998Rodl.pdf#page=2>, <https://kostochk.web.illinois.edu/docs/2000/comb1998Rodl.pdf#page=3> and <https://kostochk.web.illinois.edu/docs/2000/comb1998Rodl.pdf#page=4>, and the triple comparison on p. 239, <https://kostochk.web.illinois.edu/docs/2000/comb1998Rodl.pdf#page=5>. Their parameter called $`k`$ is of order $`n^{1/6}`$. By (8) and (10) even a single level contributes at least a constant times $`n^{5/12}`$ points for large $`n`$. A large family on a given ground set need not have any members at the desired uniformity.

Using that construction unchanged on a smaller ground set of size $`u`$ and then padding would not suffice either. Its depth is $`h=\Theta((u\log u)^{1/3})`$. Since the levels are disjoint, the required size satisfies $`k\ge c h u^{5/12}\ge c' u^{3/4}`$ for positive constants and large $`u`$. Thus $`h=O(k^{4/9}(\log k)^{1/3})=o(\log n)`$ when $`k`$ is of order $`(\log n)^2`$. This gives too few paths.

**Linear tree codes.** The proof of Schulman's tree code theorem in R. Gelles, *Coding for Interactive Communication: A Survey*, Theorem 2.2, pp. 10–11, already groups paths by their differences. See (2.2) and the subsequent union bound, <https://www.eng.biu.ac.il/~gellesr/survey.pdf#page=14> and <https://www.eng.biu.ac.il/~gellesr/survey.pdf#page=15>. See also P. Pudlák, Theorem 2.1, <https://arxiv.org/pdf/1310.5684#page=4>. A fixed relative distance $`\alpha\lt1`$ allows up to $`(1-\alpha)s`$ agreements in a suffix of length $`s`$. Our test requires fewer than $`m_i`$ agreements in all $`S_i`$ slots from level $`i`$ onward. For instance, at the root $`m_1/S_1\to0`$ in the theorem's range, since $`d/L\to\infty`$ and $`S_1\ge d(d+1)/(2L)`$. A fixed relative distance alone does not give that guarantee.

## A short check of the affirmative answer

A direct variation on random prefixes suffices if we only seek a power gain. Take $`d=\lceil 3\log_2 n\rceil`$, $`m=8`$ and $`q=\lfloor n/(2md)\rfloor`$. Give each of the $`d`$ levels of a complete binary tree $`m`$ disjoint alphabets of size $`q`$, all disjoint across levels as well. At each nonroot node choose a uniform point in each of its level's alphabets. Make all choices independent. A leaf takes the $`md`$ points on its path.

For a fixed pair of distinct leaves, every slot from their first differing bit onward uses two distinct nodes. Agreements in those slots are independent with probability $`1/q`$. The chance of at least $`m`$ agreements there is at most $`\binom{md}{m}q^{-m}`$. There are fewer than $`4n^6`$ ordered pairs, so the probability of any failure is

```math
O\bigl(n^{-2}(\log n)^{16}\bigr)=o(1).
```

Without failures a pair first differing at level $`i`$ has intersection between $`m(i-1)`$ and $`mi-1`$ inclusive. Thus all sets are distinct and every triple has a strictly largest pair intersection. The alphabets use at most $`n/2`$ points. For large $`n`$, adding the same $`\lfloor(\log_\beta n)^2\rfloor-md`$ unused points to every set gives the exact required size. There are at least $`n^3`$ sets, more than $`n^{2+c}`$ for any fixed $`0\lt c\lt1`$.

More generally, $`d=\lceil C\log_2 n\rceil`$ and a fixed integer $`m>2C`$ give failure probability $`O(n^{2C-m}(\log n)^{2m})`$. For each fixed $`r>1`$, padding to the integer part of $`(\log_\beta n)^r`$ still works. Taking $`C`$ strictly above any prescribed exponent beats that power. This argument alone gives no specific leading constant when the exponent grows with $`n`$.

## Checks on the quantitative proof

**Point count and rounding.** Before using $`M\le k`$, the inequality $`\sqrt{2kL}\le k+L/2`$ gives $`d\le k`$. Thus $`L+\log_2 d\le b`$ in the ceiling estimate. Rounding the depth down and each level size up is compatible with $`2LM\le(d+b+1)^2\le2kL`$. The common set costs $`k-M`$ additional points, once for the whole family.

**Counting failures.** A witness consists of a nonzero binary difference, with first one at $`i`$, and $`m_i`$ matching slots at levels at least $`i`$. The expected number of witnesses is

```math
\sum_{i=1}^d 2^{d-i}\binom{S_i}{m_i}q^{-m_i}\le\frac12.
```

Different pairs with that difference have identical matching slots for each fixed collection of matrices. Equality in distribution alone would not justify this count. No independence among different differences enters the expectation. At the last level, failure would mean matching every slot there, exactly the coincidence that must be excluded.

**Conditioning on a tail.** For each possible tail, expand the entropy of the conditional leaf distribution down the tree. On averaging over tails the weight of an internal node is its original visit probability. The branch entropy can increase for a particular tail, but its average under the distribution conditional on visiting the node cannot increase. If the tail meets the node's core, all $`k-|C_v|`$ points outside that core are in the tail. This still gives at least $`w_v`$ extra common points whenever $`t\ge w_v`$. The argument uses the unordered tail only.

**Scope of the upper bound.** Counting each unit of the integer weights gives a sum over $`t=0,\ldots,k-1`$. Since $`D\le k\log_2 n`$, these left endpoints cover the positive part of the integrand. The step $`h_v\le1`$ uses binary branching. The decoding step uses separation by child cores. Both conditions matter, and the four-cycle in §5 shows that general weak-triple avoidance does not imply this structure.

## Scope of the source check

The comparison covered the original and repeated questions, the prefix and overlapping-label constructions above, and searches for weak Δ-systems, weak sunflowers, uniform set families and equilateral triples in Hamming space. For uniform sets, $`|A\mathbin{\triangle}B|=2k-2|A\cap B|`$, so the last formulation additionally prescribes the weight of every binary word. Upper bounds for families of subsets of $`[n]`$, such as those of E. Naslund <https://arxiv.org/abs/2203.13370> and S. Costa and S. Della Fiore <https://arxiv.org/abs/2612.41326>, address a different direction.

The short proof shows how little alteration of an earlier construction suffices for the power gain. The quantitative argument further uses linear maps to count differences, varies the number of slots with depth and gives a converse within the stated class. The source check does not establish priority. In particular the Rödl–Thoma comparison used the technical report without a line-by-line check against the journal version.
