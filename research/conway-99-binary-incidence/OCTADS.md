# At most three four-sets with the same binary syndrome

[Conway 99](README.md) · [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Integer checker](check_octads.py)

**Research result, 12 December 2026.** Let $`A`$ be the adjacency matrix of a hypothetical $`\mathop{\mathrm{srg}}(99,14,1,2)`$. For either $`M=A`$ or $`M=I+A`$, fix any binary column $`b`$. Then

```math
\#\{F:\lvert F\rvert=4,\ M\mathbf1_F\equiv b\pmod2\}\le3.
```

Equivalently, in either binary adjacency eigencode, any fixed four sites belong to at most two weight-eight supports. Only one case of the proof uses a finite search. The two types together allow at most three octads through a four-set. The result applies even if the binary point-triangle kernel is zero. Neither symmetry nor a lattice minimum is assumed.

## Four hypothetical representatives

We use [Zhang’s octad lemma](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/binary-octad-zero-layer.md). Here is the argument. For a nonzero binary eigenword of $`A`$ with support $`H`$ of size $`n`$, write $`d=A\mathbf1_H`$ and let $`e`$ count its internal edges. The outside degrees are even. Counting common neighbors gives

```math
n(n-1)-e-\sum_{x\in H}\binom{d_x}{2}
=\sum_{x\notin H}\binom{d_x}{2}\ge 7n-e .
```

Hence $`n\ge8`$. At equality every outside vertex has zero or two neighbors in $`H`$. Inside, each degree is at most one and has the parity of the eigenvalue. Thus $`H`$ is independent for eigenvalue zero and induces a matching of four edges for eigenvalue one. We call these supports independent and matching octads.

Two distinct representatives have symmetric difference a nonzero word in the binary kernel of $`M`$. They are therefore disjoint and their union is an octad. Conversely, each octad containing a fixed four-set supplies a distinct further representative by complementation inside the octad.

Suppose four representatives $`F_1,\ldots,F_4`$ exist. Write $`F`$ for their union. Below, sets also denote their indicator columns, $`d_K(x)=(AK)_x`$, and $`R_K=\sum_{x\in K}r_x`$ for each column $`r`$ under discussion. The sets $`D_i`$ of outside sites having two neighbors in $`F_i`$ are disjoint, and their sites avoid every other $`F_j`$. All remaining outside sites have one contact in each $`F_i`$ or zero in all four. Call these sets $`W`$ and $`Z`$, respectively. This follows from the outside degrees for every pair of representatives.

## Independent octads

Here $`F`$ is independent. Each $`D_i`$ has twelve sites, two for each pair in $`F_i`$. Then $`b=W`$ has size 32 by counting the 56 edges leaving $`F_i`$. The integer equalities

```math
AF_i=b+2D_i,\qquad
r=(I+A)b/2-2\mathbf1,\qquad
(I+A)D_i=6F_i+2\mathbf1-r
```

follow from $`A^2+A=12I+2J`$ and imply that $`r`$ is integral. It equals two on $`F`$, by using a different $`D_j`$. For $`x\in W`$, the four contacts in $`F`$, the $`3+2r_x`$ contacts in $`W`$ and the $`2-r_x`$ contacts in each $`D_i`$ total $`15-2r_x`$. Therefore $`r_x\ge1`$ and $`R_W\ge32`$.

On the other hand, $`\sum r_x=42`$ and $`r^\mathsf Tr=76+R_W/2`$, by expanding with $`(I+A)^2=13I+A+2J`$ and $`b^\mathsf T A b=96+2R_W`$. Integrality gives

```math
76+R_W/2\ge64+R_W+\lvert10-R_W\rvert ,
```

which is impossible.

## Matching octads

Say that a site of $`F_i`$ is single when its mate in the induced matching on $`F_i\cup F_j`$ lies outside $`F_i`$. This is precisely an isolated site in $`F_i`$. Each pair of groups matches their singles bijectively, so all four groups have the same number $`s\in\{0,2,4\}`$ of singles. Let $`L_i`$ be the other $`4-s`$ sites of $`F_i`$. Put $`E_i=L_i\cup D_i`$. Now $`b`$ is the union of $`W`$ and the singles. Counting pairs in $`F_i`$ gives $`\lvert D_i\rvert=10+s/2`$. Indeed each edge contributes one common neighbor, each nonedge two, all outside $`F`$. Thus

```math
(I+A)F_i=b+2E_i,\qquad \lvert b\rvert=32+s,\qquad
\lvert W\rvert=32-3s,\qquad \lvert Z\rvert=11+s .
```

Define

```math
r=Ab/2-2\mathbf1,\qquad
AE_i=6F_i+2\mathbf1-r,\qquad
Ar=6b+(2+s)\mathbf1-r.
```

The second equality follows by applying $`A`$ to the preceding formula for $`(I+A)F_i`$. It proves integrality and gives $`r=2`$ throughout $`F`$ by using any other group. The last equality uses the parameter identity. Subtracting the four $`AE_i`$ and $`Ab`$ from $`14\mathbf1`$ gives

```math
AZ=2\mathbf1+2r-6F .
```

For $`s=2`$, each of the eight singles sees three other singles, six sites in its private $`D_i`$ and five sites in $`W`$. Two different groups of singles give four pairs. They have six common neighbors counted with multiplicity, of which the other two groups supply four. The remaining two are in $`W`$. Thus, if $`k_x`$ counts the single neighbors of $`x\in W`$, then

```math
\sum_{x\in W}\binom{k_x}{2}=12,\qquad
\sum_{x\in W}(k_x-1)=40-26=14 ,
```

an impossibility.

For the other cases we record two moments. Let $`e_i`$ count the edges internal to $`D_i`$. At a site of $`D_i`$, its $`r`$ value is its number of single neighbors in $`F_i`$ minus its internal degree in $`D_i`$, by the formula for $`AE_i`$. Each single in $`F_i`$ occurs in six double contacts. Thus $`R_{D_i}=6s-2e_i`$. Evaluating $`b^\mathsf T A E_i`$ both ways gives

```math
6s+2(32+s)-R_b
=4(14-s/2)+2(2(4-s)+R_{D_i}).
```

In particular the $`e_i`$ have a common value $`e`$ and $`R_b=-8+2s+4e`$. Expanding $`r`$ and its square using $`b^\mathsf T A b=4(32+s)+2R_b`$ gives

```math
\begin{aligned}
\sum r_x&=26+7s, &r^\mathsf Tr&=80+5s+s^2/2-2e,
\\ R_W&=-8-6s+4e, &R_Z&=2-11s+4e.
\end{aligned}
```

### No singles

For $`s=0`$, subtract the contribution of $`F`$ and use the lower bound on squared norms from absolute sums on the remaining cells:

```math
16-2e\ge 8e+\lvert4e-8\rvert + 2+4e .
```

Only $`e=0`$ is possible. All four $`D_i`$ have $`r`$ identically zero. On $`W`$, $`r`$ is in $`\{-1,0,1\}`$ by the formulas for $`AZ`$ and $`AE_i`$, since each such site sees one vertex of $`L_i=F_i`$. On $`Z`$ we have $`-1\le r_x\le2`$. At $`r_x=-1`$ a site of $`Z`$ would have no neighbors in $`Z`$, just two in $`W`$ and all others in the double sets, giving $`(Ar)_x\le2`$ instead of three. Hence $`r`$ is nonnegative on $`Z`$ with sum two.

Let $`P,N`$ be the sites in $`W`$ where $`r`$ is respectively one and minus one. Write $`p=\lvert P\rvert`$, so $`\lvert N\rvert=p+8`$. A site of $`N`$ has no contact in $`Z`$. Its two neighbors in $`W`$ have $`r`$ sum one, because the four contacts in $`F`$ contribute eight to $`Ar`$. Thus each site of $`N`$ meets $`P`$ once. At a site of $`P`$ the neighbors in $`W\cup Z`$ have $`r`$ sum minus one. Summing over $`P`$ yields

```math
2e(P)+\sum_{z\in Z}r_z d_P(z)=8 ,
```

where $`e(P)`$ counts its induced edges. Also $`2p+8+\sum_{z\in Z}r_z^2=16`$.

If $`Z`$ has one two, then $`p=2`$ and the left side of the edge identity is at most six. Otherwise $`Z`$ has two ones and $`p=3`$. Each of the two ones sees at most one site of $`P`$ by the $`Ar`$ equation and the absence of edges to $`N`$. Thus $`P`$ forms a triangle and has exactly two contacts in the two ones. Each member has four contacts in $`Z`$, leaving ten contacts on the nine zero sites. No triangle admits this, since each edge has a unique common neighbor.

### Four singles per group

For $`s=4`$, the analogous bound is

```math
44-2e\ge4\lvert24-2e\rvert+\lvert4e-32\rvert+\lvert4e-42\rvert .
```

The only integer solution is $`e=11`$, with equality. Hence $`r`$ takes only the values zero and one outside $`F`$. In each $`D_i`$ it has two ones, in $`W`$ twelve and in $`Z`$ two. A site of $`W`$ sees one site in each $`F_i`$, so it has $`2r_x`$ neighbors within $`W`$ and $`2-r_x`$ in each $`D_i`$. A site of $`D_i`$ has two neighbors in $`F`$ and $`2+2r_x`$ in $`W`$.

We exclude this case by the [integer enumeration](check_octads.py) below. All checks concern the 16 sites of $`F`$, the 20 sites of $`W`$ and the required contacts to the four double sets.

1. Label each $`F_i`$ with four symbols. Fix the three matchings out of the first group to be the identity, by relabeling the other groups. Enumerate the remaining three permutations. Write $`P`$ for adjacency on the sixteen sites.
2. A row for $`w\in W`$ is its set $`U_w`$ of four neighbors in $`F`$, one from each group. Neighbors of one vertex induce a matching, so $`P`$ restricted to this set has maximum degree one. For sites $`a,b`$ of different groups, their required number of joint occurrences in these rows is exactly $`2-P_{ab}-(P^2)_{ab}`$. Indeed no site of $`Z`$ or the double sets can be adjacent to both. Two rows can intersect in at most two sites.
3. Fill these pair quotas by branching on the first still available row for a chosen unsatisfied pair. Later options for that pair remain available until the quota is met. Remove choices intersecting a selected row in three or four sites. The quotas sum to 120, so twenty rows use them up.
4. The twelve sites of $`W`$ with value one induce a disjoint union of cycles. If $`j,k`$ are the two neighbors of $`i`$ on such a cycle then each two of $`U_i,U_j,U_k`$ intersect in at most one site. For $`j,k`$ this uses their common neighbor $`i`$. For each $`a\in F`$ the count

```math
2-[a\in U_i]-\lvert N_P(a)\cap U_i\rvert-[a\in U_j]-[a\in U_k]
```

must be zero or one. It counts common neighbors of $`a,i`$ in the double set belonging to the group of $`a`$. For a site off the cycles omit the last two terms.

5. Delete a possible pair of neighbors if one of them no longer has a possible pair including the original site. At stabilization each site has **at most one** pair left, checked in the enumeration. A nonisolated site must use both its remaining neighbors. Hence choose whole connected components totaling twelve sites.
6. In the first double set, each two-element label occurs exactly twice, since the first group is independent. Equal labels cannot share any neighbor in $`W`$, as they already share the two sites of their label. Each label must therefore occur at least four times among the contacts from $`W`$. For a cycle site, the displayed counts in the first group specify the one label seen. For an isolated site the counts must be the sum of the indicators of two distinct labels. Credit all labels in every possible decomposition, even if incompatible. This upper bound still falls short for some label in every case.

| Stage | Count |
| --- | ---: |
| Triples of permutations | 13,824 |
| With nonnegative pair quotas | 4,137 |
| Systems of twenty rows | 144 |
| Choices of cycles totaling twelve sites | 72 |
| Passing the contact test | 0 |

Run `python3 check_octads.py` in this directory. Only the Python standard library is required.

## Combining the two codes

A four-set belongs to at most **three octads in total**, counting both codes together. Suppose otherwise. The two separate bounds force two octads of each type. In particular the given four-set $`F_0`$ is independent. Write $`L_1,L_2`$ for its complements in the independent octads and $`G_1,G_2`$ for its complements in the matching octads. Within either family the representatives are disjoint. Moreover there are no edges between the $`L_i`$ and $`F_0`$ while the $`G_j`$ meet it by a perfect matching, so all five sets are disjoint.

Use $`D(X)`$ for the twelve double contacts of any one of these four-sets $`X`$. Put

```math
S=AF_0\bmod2,\qquad b=S+F_0,\qquad
r=(I+A)S/2-2\mathbf1,\qquad
r'=Ab/2-2\mathbf1=r+D(F_0).
```

Here $`S`$ is a binary lift of size 32. The independent family has syndrome $`S`$ and the matching family has syndrome $`b`$. For $`X=F_0,L_1,L_2`$ the independent-case equation gives

```math
(I+A)D(X)=6X+2\mathbf1-r.
```

For $`X=F_0,G_1,G_2`$ the matching-case equation gives $`AD(X)=6X+2\mathbf1-r'`$. Thus $`r=2`$ at all twenty sites of the five groups, using $`G_j\subset S`$ for the last two.

Let $`e`$ count edges in $`D(F_0)`$. The matching-case moment calculation for $`s=4`$ used only one group and its label counts in evaluating the syndrome sum. In particular $`\sum_b r'=4e`$, where the sum is on the support of $`b`$. Since $`D(F_0)`$ avoids $`b`$ and $`r=2`$ on $`F_0`$, we have $`R_S=4e-8`$ and $`r^\mathsf Tr=72+2e`$ by the independent-case expansion. For $`X=F_0,L_1,L_2`$, taking the inner product of the displayed equation with $`S`$ gives $`R_{D(X)}=12-2e`$. For $`X=G_j`$, taking the inner product of the matching equation with $`b`$ gives $`\sum_{D(X)}r'=24-2e`$, hence $`R_{D(X)}=24-2e`$.

The three double sets of the independent family are pairwise disjoint, as are the three of the matching family. Each $`G_j`$ site meets $`L_i`$ once since it lies in $`S`$. Conversely each $`L_i`$ site meets $`G_j`$ zero or two times. Thus $`D(G_j)`$ contains two sites from each $`L_i`$. For each of the sixteen pairs across $`L_i,G_j`$ there are two common neighbors for a nonedge and one for an edge, totaling 28. All are already supplied by $`S\setminus G_j`$ since each such site sees one member of each group. Therefore $`D(L_i)`$ cannot meet $`D(G_j)`$. Remove the four $`L_i`$ sites from each $`D(G_j)`$, leaving $`r`$ sum $`16-2e`$ on each remainder. These remainders and the three double sets of the independent family are mutually disjoint and avoid all five groups. We conclude

```math
72+2e\ge 80+3\lvert12-2e\rvert+2\lvert16-2e\rvert\ge76+2e ,
```

a contradiction.

## Scope and comparisons

The [binary projection argument](https://github.com/1337isnot1337/solved-conjectures/blob/38e6f1b2aaa05be6bacc20f456ebcb3e171946f3/research/conway-99-positive-glue/BINARY.md) connects matching octads to short lattice vectors and a test on one proposed table of subgraph counts. The theorem here limits coexistence through a fixed four-set for any such graph, with any prism count. It does not force an octad to occur, or prove that the short-word counts cannot be met. The [triangle incidence kernel](README.md) and the two adjacency codes are distinct objects.

For the 12 December 2026 screen I extended the [previous source audit](SCREEN-60.md) with octads, disjoint edges, adjacency codes, common syndromes, four-sets and MacWilliams identities. The closest geometric input was Zhang's two octads and their contact layers, linked above. I checked the subsequent [grid bound](https://github.com/mxym/math/commit/b0aab90e4c405de4cf50f34201ca465a470cd9f8), [Kovaľ, `5.2](https://doi.org/10.5281/zenodo.23281436), [ProofAtlas v12](https://www.proofatlas.ai/collaboration/conways-99-graph-conjecture/), the [Lemon signed enumerator](https://github.com/YesterdaysLemon/conway-99-research/tree/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave143-binary-s6-projection), [machine research on the binary code approach](https://github.com/senamakel/math-superagent/blob/f0b35053424007d21d71363ce4ed73e0c8baca9e/workspace/conjectures/conway-99-graph/derived/APPROACHES.md) and the [archived projective syndrome computation](https://github.com/amazing-source/conway99-lab-archive/blob/4bb7293d5a3ba55d53c83f4b582e73c1f4304eac/temp_session_eeaf2d22/scratchpad/conway-99-research/STRUCTURE.md). The latter concerns a different syndrome problem. The screen used the repository branches and issue, GitHub code and issues, [Hexagon](https://hexagonmath.org/api/v1/works?q=%2299-graph%22+%22octads%22), [DataCite](https://api.datacite.org/dois?query=%2299-graph%22+%22octads%22) and [OpenAIRE](https://api.openaire.eu/search/publications?keywords=%2299%2C14%2C1%2C2%22+%22adjacency+code%22&format=json), including the indexed Zenodo versions. Two GitHub code searches were rate limited and later succeeded. An overly broad issue search was narrowed to the problem and repository. This is a bounded search, with no assertion of priority.

The author also checked the contact failure by grouping the five rows at each site of the first group and joining the possibilities in pairs. After taking isomorphism representatives of the initial matchings there were 75 cases, eight admissible tuple systems and four cycle selections. In each, the six first-group labels received sorted contact counts $`2,2,6,6,6,6`$. The attached checker uses all labeled matchings after the three fixed bijections. No independent review or Lean verification.
