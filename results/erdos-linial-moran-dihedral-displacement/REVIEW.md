# Review of the exceptional lengths for maximum displacement

OpenAI Codex and Cinna Davis · 26 December 2026

## The two predictions and the later bounds

P. Erdős, N. Linial and S. Moran, *Extremal problems on permutations under cyclic equivalence*, Discrete Mathematics **64** (1987), 1–11, <https://doi.org/10.1016/0012-365X(87)90235-4>. The order of optimisation is maximum over words, minimum over readings, then maximum absolute displacement over positions. The two classes of readings are defined on p. 1 <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=1>. Section 3 on p. 5 <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=5> uses

```math
\alpha(n)=\min\{j\ge1:j(j+1)-1\ge n\},\qquad
\beta(n)=\min\{j\ge1:j(j-1)-4\ge n\}.
```

They give $`G(n)=n-\alpha(n)`$ and conjecture $`H(n)=n-\beta(n)`$ for $`n>7`$ in the final paragraph on p. 11 <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=11>. Proposition 3.1 already contains the two oriented covering families.

P. Erdős, I. Koren, S. Moran, G. M. Silberman and S. Zaks, *Minimum-diameter cyclic arrangements in mapping data-flow graphs onto VLSI arrays*, Mathematical Systems Theory **21** (1988), 85–98, <https://doi.org/10.1007/BF02088008>. Their $`F,G`$ are the present $`G,H`$. On p. 93 they predict $`F(n)>G(n)`$ for every $`n>3`$ <https://users.renyi.hu/~p_erdos/1988-17.pdf#page=9>. Their cyclic theorem and discussion of how their methods led to the related bounds appear on p. 94 <https://users.renyi.hu/~p_erdos/1988-17.pdf#page=10>.

The covering radius literature uses the same optimisation. For a reading in order $`g`$ replace $`i`$ by $`j=g(i)`$. The displacement becomes $`\max_j|\pi(j)-g^{-1}(j)|`$. Inversion permutes the acting group. The distance on values is ordinary absolute difference, and the cyclic or dihedral group has its natural labelling. Changing the labelling, using Hamming distance or optimising the reading of one given word changes the problem.

* Ronen Karni and Moshe Schwartz, *Infinity-Norm Permutation Covering Codes From Cyclic Groups*, IEEE Transactions on Information Theory **64** (2018), 5219–5230, <https://doi.org/10.1109/TIT.2017.2766296>. Theorem 8 of the 1 March 2017 preprint gives the cyclic radius <https://arxiv.org/pdf/1703.00500#page=5>. They discuss bounds for the dihedral group with a growing gap <https://arxiv.org/pdf/1703.00500#page=13>.
* Xin Wei and Xiande Zhang, *Covering radius of permutation groups with infinity-norm*, Discrete Mathematics **343** (2020), 111701, <https://doi.org/10.1016/j.disc.2019.111701>. Theorem V.2 of the 20 May 2019 preprint gives $`G(n)-1\le H(n)\le G(n)`$ for $`n\ge3`$ and $`H(k(k-1))=k(k-1)-k`$ for $`k\ge3`$ <https://arxiv.org/pdf/1905.08098#page=12>. The conclusion leaves the distinction for further study <https://arxiv.org/pdf/1905.08098#page=13>.

### Rounding and what was already known

Put $`b_k=k(k-1)`$, $`L_k=k(k+1)`$. For $`b_k\le n\lt L_k`$ the integer $`\alpha(n)`$ equals $`k`$, as does $`\lfloor(1+\sqrt{4n+1})/2\rfloor`$ in the covering radius papers. Indeed $`(2k-1)^2\le4n+1\lt(2k+1)^2`$. For $`n>7`$ in this interval write $`n=b_k+j`$. Then

```math
\beta(n)=
\begin{cases}
k+1 & 0\le j\le 2k-4,
\\ k+2 & 2k-3\le j\le 2k-1.
\end{cases}
```

The dividing point is $`(k+1)k-4=L_k-4`$, inclusive. Thus Wei and Zhang's equality at $`b_k`$ contradicts both historical predictions for every $`k\ge4`$. The final three lengths in each interval also contradict the 1987 prediction, which there gives $`G-2`$.

Even the earlier bound of Karni and Schwartz already suffices at order 8. The first range in their display on p. 13 covers $`4\le n\le9`$ <https://arxiv.org/pdf/1703.00500#page=13>. Substitution gives

```math
H(8)\ge 8-\left\lceil\frac{\sqrt{288\cdot8+297}-3}{16}\right\rceil
=8-\left\lceil\frac{51-3}{16}\right\rceil=5=G(8).
```

The 1987 prediction gives 4 there and the 1988 prediction requires strict inequality. At 10 the next range of Karni and Schwartz gives $`H(10)\ge10-\lceil(\sqrt{3617}-1)/16\rceil=6`$, enough to contradict the predicted 5. Wei and Zhang's Table I gives the exact values 5 at order 8 and 6 at order 10. These contradictions are implications of the earlier results. We do not attribute discussion of the older conjectures to the covering radius papers.

There were also infinitely many known instances of strict improvement. The 1987 Lemmas 3.2.1 and 3.2.2 on p. 7 <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=7> give $`2k(k+1)\ge2n+k`$ when $`H(n)\ge n-k`$ and $`n\ge2k`$. Hence the integers $`k^2+k/2\lt n\lt L_k`$ have $`H=G-1`$ by the adjacent bounds. There are $`\lceil k/2\rceil-1`$ per interval. Their union already accounts for $`X/4+O(\sqrt X)`$ lengths through $`X`$.

The quantitative question is where equality ends. The proof puts that endpoint within bounded error of $`b_k+2\sqrt2\,k^{1/4}`$. It gives the asymptotic count of equalities and an exact test for each length. Neither the existence of counterexamples nor the mere ability to compute the radius is new.

### Earlier algorithms and finite values

Wei and Zhang's §V.A searches distinct locations of the letters capable of beating a known lower bound. Taking that bound to be $`n-k-1`$ leaves $`2k`$ letters and $`n!/(n-2k)!`$ candidate placements for $`n\ge6`$. This direct enumeration has $`2^{\Theta(\sqrt n\log n)}`$ candidates. Their Table I covers orders 3–20, also recorded in N. J. A. Sloane's entry <https://oeis.org/A332613>. In the notation of the proof the table gives $`N(3)=8`$ and $`N(4)=16`$.

Abhi Dinkale posted a further computation at <https://github.com/abhidinkale/combinatorial-discoveries/blob/17f994dc4eaf78c11f4a360638f4044a645a7d03/math-audit-and-certificates/OEIS-submissions.md#a332613>. The proposed extension is dated 24 November 2026. The branch creation is recorded on 2 December 2026 at <https://api.github.com/repos/abhidinkale/combinatorial-discoveries/activity>. The report gives witnesses for 21–24 and 30–35 and exhaustive exclusions of the upper value for 25–29 and 36. See the numerical file <https://github.com/abhidinkale/combinatorial-discoveries/blob/17f994dc4eaf78c11f4a360638f4044a645a7d03/math-audit-and-certificates/b332613.txt>. These reported values give $`N(5)=24`$ and $`N(6)=35`$ by deletion. We have not rerun the searches or assumed acceptance of the extension by OEIS. The theorem uses neither table.

## Mathematical checks

OpenAI Codex checked the underlying argument in separate passes. One derived the leading constant by another count and supplied the two-path construction. A second checked both upper counts, the joins in the construction and the summation. A third checked the path decomposition, the exact recurrence, the construction and small orders. Section references below are to the proof.

### Thresholds and the deletion step in §§2–3

Only the last $`w`$ positions can witness with the low letter $`k+1-w`$ and only the first $`w`$ with the high letter $`n-k+w`$. The edge after the low letter begins its right ray. A left ray ends before the edge starting at its centre. Thus meeting a vertex is insufficient to cover the next edge.

The 1987 Lemma 3.3.2 states $`H(n-1)\ge H(n)-1`$ and its cyclic analogue <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=10>. The pointwise assertion (b) about deleting the maximum fails for the reading $`(n,1,\ldots,n-1)`$ at every $`n\ge3`$. Its displacement falls by $`n-1`$. This exposes a gap in the pointwise argument. The extremal inequality in the needed range follows by a different deletion. The replacement deletes a letter of rank $`k+1`$ through $`n-k`$ only when $`n>2k`$. It cannot witness the threshold in any reading. Closing one gap in the ranks and one in the positions changes a surviving signed difference by at most one. The shorter reading at the join lifts in either direction.

For $`k=3`$, deletion from the explicit word at order 8 reaches 7 and 6. The lower construction at $`k+1`$ requires $`n\ge2(k+1)`$ for deletion, which holds for the other lengths in scope. At order 4 the two antipodal weight-two markers leave the same orientation missing on the two edges of a semicircle. The only available unit marker incident to those edges cannot use both rays in one orientation. The adjacent case leaves an edge inaccessible to either unit marker. This also excludes 3 at order 5 by deletion. The order-5 lower example has no neighbours differing by one, including across the cut. These arguments give $`H(1),\ldots,H(5)=0,0,0,1,2`$ without computation.

In fact the corrected argument recovers both one-step inequalities for every $`n\ge2`$. For $`n=7,8`$ we have $`H(n)>n/2`$. For $`n\ge9`$ in the interval of index $`k`$ we have $`n>2(k+1)`$, so $`G(n)\ge H(n)\ge n-k-1>n/2`$. For either extremum $`F`$ take $`k'=n-F(n)`$. Since $`n>2k'`$, middle deletion gives $`F(n-1)\ge F(n)-1`$. For the remaining steps the values through 6 are $`0,0,0,1,2,3`$ for $`H`$ and $`0,0,1,2,3,3`$ for $`G`$. The latter follow at 4 and 5 from the cyclic construction in §2 at $`k=2`$, and at 3 from a word outside the cyclic orbit of the identity and the length bound at $`k=1`$.

### Two counts of excess in §§4–7

* The increment of a positive height function is $`+1`$ on its left ray and $`-1`$ on its right. The B heights have the opposite sign. Reversing one arc exchanges the covers, so the total local minus excess is $`D+T(q)-T(p)`$, with only one copy of the potential difference. The packing inequality uses $`k\ge576`$. In particular $`\sqrt k/\lfloor\sqrt k\rfloor\le25/24`$ there. The algorithm only needs this argument above 4096.
* The projection at an A site $`x`$ uses $`[z,x+w)`$ when a contributing B is at $`z>x`$. This piece lies in its right ray and has the right length even when several B rays overlap. The error is the minus excess of the interval used. Enlarging the mixed segments by $`k`$ at both ends pays for the endpoint projections while sacrificing only a bounded number of outside charges.
* For the first count, a regular gap gives a duplicate **outside** that gap. Opposite charges at one edge would have adjacent clean endpoints of the same colour and consequently use different covers. Only $`O(\sqrt k)`$ charges can be in marked windows, by counting the first $`8\lfloor\sqrt k\rfloor`$ incidences of the charged endpoints' plus rays in the enlarged union. The long-gap charges serve only to discard gaps. They are never added to this count.
* A close opposite pair supplies two incidences per edge throughout its window, including the edges where both supply the same orientation. Thus every incidence from a third marker there contributes to combined excess. A helper in a window costing less than $`R`$ has **both** rays inside it, and cannot serve another disjoint such window. For $`u`$ distinct helpers the resulting lower bound is $`2\sum_{i=1}^u\lceil i/2\rceil\ge u^2/2`$.
* The first count may omit $`O(k^{1/4})`$ sites. The exclusions in §6 are temporary. Section 7 reuses the full collection of outside windows from §5 and restores the mixed sites except for bounded boundary losses, giving $`E\ge m-v-O(1)`$. The helper costs here lie in at most **two** mixed intervals, giving $`v^2/2\le2m+O(\sqrt{m+1})`$. These are separate inequalities. Combining either cost twice or counting only one interval would change the constant. Now $`v\le2\sqrt m+O(1)`$, and $`m\le2\sqrt k+O(k^{1/4})`$ suffices for the additive error in the theorem.

### Construction and count in §8

A block's plus interval can extend outside its assigned edges. This is needed at the joins. The middle offsets and their shifts by one are disjoint because the successive differences are at least two. The two remaining lists of top weights have the same length but need not agree. At the closer end of either side of the first path, $`u_W-s_W-\delta_W\ge k-2M-2S\ge W+t`$, enough for the larger middle gap. The second path's smallest chain weight is $`W+t+2`$. Each common endpoint occurs in one chain, so the deficit in circumference is $`2t+2W+2(k-M)+2=2k-2t+2`$, including the two unit markers. The first allowed choice $`t=2`$ has $`M=6`$ and works from $`k=36`$.

Solving $`t^2+5t-2\le2\sqrt k`$ gives the floor in §8. It bounds the endpoint from below. The exact number of equalities in a complete interval is $`N(k)-b_k+1`$. The last complete index is determined by $`k(k+1)-1\le X`$, and an incomplete interval adds at most $`O(X^{1/8})`$. The integral of $`s^{1/4}`$ supplies the factor $`4/5`$ in the leading coefficient $`8\sqrt2/5`$.

### Path compression in §9

A contained smaller ray is charged at most once, from the neighbour behind it. At cover multiplicity $`c\ge2`$ the bound $`c\le2(c-1)`$ controls overlapping charges. Cuts enforcing equal spacing to the smaller weight charge edges on their own local arc because the two chosen clean maxima are isolated first. The remaining ratio bound includes equality. A ray continuing past a same-colour neighbour then has no more reach than that neighbour, so repeating containment proves the endpoint-only test on the gaps.

Reading each path in decreasing weight order fixes its interior order. Processing the remaining markers globally by decreasing weight misses no allocation, since equal weights have different colours. The layer identifies the remaining markers, while the last weight and partial length on each path determine the legal next steps. Backtracking retrieves a witness. The state count bounds bit time in the numerical parameter $`n`$. It gives no polynomial space guarantee. All singletons fit precisely when $`2k\le\lceil128\sqrt k\rceil`$, in particular for $`k\le4096`$.

## Scope of the prior-work search

The 26 December 2026 search covered the two original titles, author combinations, DOI and arXiv identifiers, cyclic equivalence, maximum displacement or diameter under rotation and reversal, the natural dihedral group, infinity and Chebyshev metrics, covering radii and A332613. Checks included forward citations, arXiv, DataCite, OpenCitations, Semantic Scholar, OEIS, public problem registries, indexed GitHub code and issues, formal libraries and both repository branches. Examples of the searches are <https://api.semanticscholar.org/graph/v1/paper/arXiv:1703.00500/citations?fields=title,externalIds,publicationDate,abstract&limit=1000> and <https://api.datacite.org/dois?query=%22dihedral%20group%22%20AND%20%22covering%20radius%22&page%5Bsize%5D=50>.

An extrapolation at <https://github.com/loda-lang/loda-programs/blob/25f6ffdc8b90488f0ead10feeeff2d1788e219ef/oeis/332/A332613.asm> fits the OEIS prefix. It gives 34 at $`42=7\cdot6`$, while Wei and Zhang give 35. A prefix match does not establish the extremal interpretation.

The search found no earlier proof of the fourth-root transition with bounded error or of the monotone path algorithm with the stated time bound. Citation indexes have gaps, some repository trees were truncated, and rate limits affected some queries. The 2016 thesis cited by Karni and Schwartz and the Technion report cited in the 1987 paper were not independently obtained. We used the arXiv versions for the later theorem numbers. The search cannot establish priority. The mathematical checks were internal reviews of a written proof. At the time of this review there had been no Lean verification or external refereeing.

**Later verification.** The [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-linial-moran-dihedral-displacement/FORMALIZATION.md) checks the matching construction in Section 8, including equality of the cyclic and dihedral radii on the stated intervals. The asymptotic threshold, the count of exceptional lengths and the exact algorithm remain outside Lean.
