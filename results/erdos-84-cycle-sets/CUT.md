# Encoding chords through one cut

This is the local counting argument for the square-root saving in the [cycle-set problem](https://github.com/1337isnot1337/solved-conjectures/issues/820). All constants below are absolute. The proof is by OpenAI Codex for Cinna Davis's project.

## 1. Set-up and assertion

Let $`n`$ be large, $`L=\lceil\log_2 n\rceil`$ and $`n^{0.49}\le q\le n`$ an integer. Label an $`h`$-cycle with $`h\le n`$ by $`1,\dots,h`$ in order. Work with a family of distinct pairs $`(a,b)`$, $`1\le a\le j\lt b\le h`$, for some fixed cut $`j`$. Each pair gives a path of the same length $`s`$ between $`a`$ and $`b`$.

* For $`s=1`$ the paths are chords, so $`(1,h)`$ is excluded.
* For $`s=2`$ the paths are $`a w_a b`$ with $`w_a`$ off the cycle. Different left endpoints use different outside vertices. Several paths at the same left endpoint use the same outside vertex.

Assume $`b-a\gt s`$. Call the pairs links. We say a subfamily forces a cycle length if its paths together with the given cycle contain a simple cycle of that length. Assume

```math
 \text{no subfamily of at most }q/L^2\text{ links forces }q\text{ distinct lengths}. \tag{1}
```

**Cut lemma.** For $`q^2/L^8\le m\le C_0 q^2`$, the number of possible sets of $`m`$ links satisfying (1), for fixed $`h,j,s`$ and outside assignments if needed, has base-two logarithm at most

```math
 O_{C_0}\!\left(m\left[1+\log_2^+(q^2/m)\right]^2\right). \tag{2}
```

Here $`\log^+ t=\max(0,\log t)`$. We will first give short descriptions of the possible coordinates in each of a collection of rows. Their number and sizes will be bounded using (1). We only need (2) for an absolute $`C_0`$.

## 2. Extracting many labels with a few objects

We use the following form of the argument in [Nenadov, Lemma 3.1](https://arxiv.org/html/2501.09904v2#S3). Consider a bipartite array with $`u`$ rows and $`v`$ columns and at least $`\delta uv`$ labelled cells. Suppose any label occurs at most $`D`$ times in any one row or column. If $`1\le r\le u`$, then some $`r`$ rows and $`O_{\delta,D}(1+v/r)`$ columns exhibit at least $`\delta v/(2D)`$ distinct labels.

Indeed take the $`r`$ rows with most labelled cells. Until $`\delta v/(2D)`$ labels have been seen, more than $`\delta rv/2`$ of their cells still carry unseen labels. A column with at least $`\delta r/2`$ such cells contributes at least $`\delta r/(2D)`$ new labels. This proves the assertion. We use copies of the same objects on both sides when convenient. In particular among $`b`$ distinct integers, $`O(\sqrt b)`$ of them determine $`\Omega(b)`$ positive differences. Use the absolute difference off the diagonal, $`D=2`$ and $`r=\lceil\sqrt b\rceil`$, when $`b\ge 2`$.

Write

```math
 x=a+b,\qquad y=b-a.
```

For two different links there is a cycle of length

```math
 |a-a'|+|b-b'|+2s
 =\max\{|x-x'|,|y-y'|\}+2s \tag{3}
```

except that when $`s=2`$ and $`a=a'`$ we use $`|b-b'|+2`$ instead. Indeed the two intervals between corresponding endpoints lie on opposite sides of the cut. In the exception just use the two edges at $`w_a`$ and the interval between the right endpoints. This calculation also covers a common right endpoint, with distinct left endpoints, by letting one rim interval have length zero.

A set of links with both $`x`$ and $`y`$ injective has size $`O(q)`$. Otherwise take a sufficiently large constant times $`q`$ of them, put the cycle lengths (3) with the stated exception in a square array off the diagonal, and apply the array argument with $`r=\lceil\sqrt q\rceil`$. In a row or column a given length fixes one of two absolute coordinate differences with one of two constant offsets, hence has bounded multiplicity. This would violate (1). The same proof works if one coordinate is constant and the other is injective. These arguments give absolute bounds uniform for $`q`$ in the stated range, since $`O(\sqrt q)\le q/L^2`$ for sufficiently large $`n`$.

Take a maximal collection with both coordinates injective. Every link has at least one coordinate among the corresponding coordinates of this collection. Assign each link to one such coordinate, breaking ties arbitrarily. Thus there are $`O(q)`$ rows, each having a constant coordinate $`z`$ and a varying coordinate $`u`$, with at most $`O(q)`$ values in each row. We handle the two choices $`(z,u)=(y,x)`$ and $`(x,y)`$ separately.

Here is a second consequence of the array argument. Given $`b\ge q/L^{20}`$ distinct values of $`u`$ in a fixed row, call their links the base. Among arbitrary links of this orientation, the ones satisfying

```math
 |u-u'|\gt |z-z'|\qquad\text{for at least }b/10\text{ base links }(z',u') \tag{4}
```

have only $`O(q)`$ different values of $`u`$. Otherwise choose one representative for each of a large constant times $`q`$ distinct values. Use the base against the representatives, labelling just the cells of strict dominance. The label in (3) is $`|u-u'|+2s`$ since equality of a left or right endpoint would give equal coordinate differences. Multiplicity is at most two in either direction. We may take $`r=\lceil\sqrt q\rceil\le b`$, contradicting (1) again.

## 3. Short lists for the rows

We prove the following for any remaining subset of the assigned links of one orientation. For each integer $`b`$ with $`q/L^{20}\le b\le q`$, there exist

* one list of $`O(q)`$ varying values shared by all rows,
* $`O((q/b)^2)`$ further lists of $`O(q)`$ values each, and
* for each row a choice of at most one further list,

such that in each row the shared list and the chosen list miss only $`O(b)`$ of its remaining values. In the proof, the row names and the lists may depend on the family.

If every row has fewer than $`b`$ entries this holds at once. Otherwise, among all sets of $`b`$ entries in a row, choose a set of minimum diameter $`T`$ in the varying coordinate. This is our base, in row $`z_0`$. We have $`T\gt0`$. Put the values from (4) on the shared list and discard links covered by that list. A surviving link has at least $`9b/10`$ of the base values in the closed interval

```math
 [u-|z-z_0|, u+|z-z_0|].
```

Consequently for every one of the middle half of the ordered base values we have the strict inequality $`|u-u'|\lt |z-z_0|`$, by discarding $`\lceil b/4\rceil`$ entries from each end. In particular there is no surviving link on row $`z_0`$. Call the retained middle set $`B`$. In $`B`$ select $`O(\sqrt b)`$ links exhibiting at least $`c b`$ distinct positive differences of $`u`$, by Section 2, where $`c\gt0`$ is absolute. Write $`D_B`$ for these differences. They all lie in $`[1,T]`$.

Partition the row coordinates into intervals $`[iT,(i+1)T)`$ for integers $`i`$. Call a surviving row large if it still has at least $`b`$ entries.

**Bound on occupied intervals.** Only $`O((q/b)^2)`$ intervals contain large rows. We explain separately the two geometric configurations. If there are many such intervals, take one large row per interval on one side of $`z_0`$, keeping one residue class of $`i`$ modulo three. We can therefore extract any required $`O((q/b)^2)`$ of these rows with mutual gaps greater than $`T`$, at the cost of an absolute factor. The constant required below will be fixed. Choose one surviving link in each selected row so that their left endpoints are all distinct and their right endpoints are all distinct. This is possible greedily. In a row each endpoint is injective, $`q/b\le L^{20}`$, and $`b`$ is larger than any fixed power of $`L`$ used here for sufficiently large $`n`$. The strict inequalities with $`B`$ ensure no tie with a base endpoint.

*Suppose $`z=y`$.* Within $`B`$ two links are ordered $`a_1\lt a_2\lt b_1\lt b_2`$. Their varying difference is $`d=(a_2-a_1)+(b_2-b_1)`$. Each selected link $`(a_0,b_0)`$ encloses all those in $`B`$ if its row has $`y\gt y_0`$, and lies inside all of them if $`y\lt y_0`$. In the first case, there is a cycle of length $`y-d+3s`$. Use the link from $`b_0`$ to $`a_0`$ and inside that interval go along the rim to $`a_1`$, use the first link, go back to $`a_2`$, use the second link and go forward to $`b_0`$. In the second case, there is a cycle of length $`h-y-d+3s`$. Go forward around the full rim replacing the arc from $`a_1`$ to $`b_2`$ by the first link, the backward walk from $`b_1`$ to $`a_2`$ shortcut by the selected inner link, and the second link. Each walk is simple by the stated orders. For different selected rows the translates of $`-D_B`$ are disjoint. Just $`\lceil q/(cb)\rceil`$ such rows contradict (1).

*Suppose $`z=x`$.* Within $`B`$ two links are nested, $`a_1\lt a_2\lt b_2\lt b_1`$, with $`d=(a_2-a_1)+(b_1-b_2)`$. The selected links have both endpoints strictly to the right of the corresponding base endpoints for $`x\gt x_0`$, or both to the left for $`x\lt x_0`$. Reflect the rim order in the second case. This causes no problem for $`s=2`$ because the selected and base links in this tour have pairwise distinct endpoints on both sides and hence distinct outside vertices even after reflection. For any two selected links put

```math
 D=|a_3-a_4|+|b_3-b_4|=\max\{|x_3-x_4|,|y_3-y_4|\}.
```

Order them by $`a_3\lt a_4`$. The eight endpoints occur in the order

```math
 a_1,a_2,a_3,a_4,b_2,b_1,\min(b_3,b_4),\max(b_3,b_4).
```

Use the four links and the rim intervals from the second endpoint to the third, fourth to fifth, sixth to seventh, and eighth around to first. These form one simple cycle of length $`h-d-D+4s`$. Numbering the endpoints $`1,\dots,8`$, the tour is $`1,6,7,3,2,5,4,8,1`$ when $`b_3\lt b_4`$ and $`1,6,7,4,5,2,3,8,1`$ otherwise.

To obtain $`k=\lceil q/(cb)\rceil`$ different values of $`D`$ separated by more than $`T`$, take $`(k+1)^2`$ selected links. In increasing order of their left endpoints, a monotone subsequence of their right endpoints has at least $`k+1`$ terms by Erdős–Szekeres. For increasing right endpoints the distances from the first link are successive differences from its $`x`$ value, with gaps greater than $`T`$. For decreasing right endpoints the distances from the first use $`y`$ instead. Along that subsequence $`y`$ is strictly decreasing and every step in $`y`$ has magnitude at least that of the corresponding step in $`x`$, again greater than $`T`$. These distances give disjoint translates of $`-D_B`$, contradicting (1).

In both cases the number of links used is $`O(\sqrt b+(q/b)^2)=o(q/L^2)`$. This proves the bound on occupied intervals.

**One list per occupied interval.** In such an interval consider only links of its large rows still uncovered. Repeatedly pick a row with at least $`100b`$ uncovered entries, choose a uniformly random one of these entries, add its varying value to the list, and cover that value throughout the interval. If it is possible to stop with $`O(q)`$ choices, the required list exists.

For precision, fix an absolute large constant $`A`$ and try to make $`M=\lceil A q\rceil`$ choices, with an arbitrary deterministic rule for choosing the row. If no run stops early, the $`M`$ varying values are distinct. Given the preceding choices, for any one earlier value at most $`4b`$ of the available entries in the chosen row are within distance $`T`$ of it. Indeed a closed interval of length $`2T`$ can be covered by four intervals of diameter less than $`T`$, each containing fewer than $`b`$ entries by minimality of $`T`$. Thus the expected number of unordered pairs with varying difference greater than $`T`$ is at least $`(1-4/100)\binom M2`$. In some run at least half the pairs have this property. The fixed row coordinates in our interval differ by less than $`T`$. Therefore every such pair gives (3) with the varying difference dominant, of multiplicity at most two per row and column in the square array of choices. Section 2 with $`r=\lceil\sqrt q\rceil`$ gives the contradiction to (1) for $`A`$ sufficiently large. This proves existence of the lists, leaving fewer than $`100b`$ entries per row, including the rows that were never large.

## 4. Counting

Record the row names, using $`O(qL)`$ bits. Starting from all assigned links, apply Section 3 with $`b_i=\lceil q/2^i\rceil`$ for $`0\le i\le\lfloor 20\log_2 L\rfloor`$. At each step record all the listed values and the assignment of lists to rows, and remove the covered links. The lists, indices and counts cost $`O(q L^{43})`$ bits in total since all coordinates are at most $`2n`$. The final uncovered links cost $`O(q^2/L^{19})`$ bits by listing them individually. Both costs are $`O(m)`$ for the given range of $`m`$.

At stage $`i`$ each row can use only $`O(q)`$ values, giving $`O(q^2)`$ possible positions. There are at most $`\min(m,C q^2 2^{-i})`$ newly covered links for an absolute $`C`$, by the preceding stage's remainder bound, and by the initial row bounds when $`i=0`$. Taking an absolute $`C'`$ large enough, the usual binomial estimate gives a recording cost at most

```math
 O\!\left(t_i\log_2(e C' q^2/t_i)\right),\qquad
 t_i=\min(m,C q^2 2^{-i}).
```

For instance encode the size and the rank of the subset among subsets of that size in lexicographic order. Sum until $`2^i`$ first exceeds $`C q^2/m`$, using the bound with $`m`$ on the initial stages and a geometrically decaying bound $`O((1+i)q^2 2^{-i})`$ thereafter. This gives (2), including both orientations. No assumption on the distribution of the coordinates along the given cycle was used.
