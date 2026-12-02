# Coarse isosceles concentration and matching-spectrum bounds

**Erdős #217, issue #1188. Partial obstruction beyond squares.** Consider an asymptotic sequence with finitely many distinct coarse center atoms $`x_i`$ of positive weights $`w_i`$ summing to one, and $`o(n)`$ total outliers. The multiplicity profile forces substantial point concentration or coarse isosceles structure. For a coarse distance spectrum consisting of matchings, the inequality below keeps each band's active vertex mass. It does not assume that all inter-center distances are distinct.

## The coarse isosceles concentration inequality

After deletion of $`o(n)`$ vertices, each cloud has radius $`o(1)`$ in the common normalization about its $`x_i`$, and size $`w_i n+o(n)`$. Distinct positive coarse center distances and the near-zero internal band are then disjoint. Let $`B`$ be the set of unordered distinct center pairs $`\{i,j\}`$ for which some *third* center $`x_k`$ is equidistant from $`x_i,x_j`$. Put $`Q=\sum_i w_i^2`$. Then
```math
 Q+2\sum_{\{i,j\}\in B}w_iw_j\ \ge\ 1/4.
```

In fact the lower bound on the number of retained pins is obtained by summing $`\binom{d}2\ge d-1`$ at each original rank $`j`$: at least $`(2j-n)_+-o(n)`$ pins at any color, as deleting $`o(n)`$ vertices costs at most three edges per deleted vertex per color. The degree-three cap follows from no four concyclic points. Summing $`j=1,\ldots,n-1`$ gives $`n^2/4-o(n^2)`$. For the upper bound, every base has at most two apices, by no three collinear points. Bases within single clouds supply at most $`Q n^2+o(n^2)`$ pins. A base across distinct clouds can only occur for a pair in $`B`$: an apex in the same cloud as either endpoint would put its two equal legs in disjoint bands, and an apex in another cloud must have equal coarse distances to the two endpoints. The distinct-cloud bases therefore add at most $`2n^2\sum_B w_iw_j+o(n^2)`$.

In particular if the centers have no isosceles triples, then $`Q\ge1/4`$. Five or more equally weighted centers in such a configuration are excluded regardless of the number of pairs sharing a coarse length. This also excludes some configurations with coarse isosceles triples: their base weight must meet the displayed lower bound.

## An active-mass refinement for matching spectra

Suppose the centers have no isosceles triples. Each positive coarse length $`d`$ has a matching on center indices. Let $`s_d`$ be the sum of the active center weights in that matching and $`M_d=\sum_{\{i,j\}:|x_i-x_j|=d}w_iw_j`$ the corresponding edge mass. With $`r=j/n`$ and
```math
 F_s(r)=\max\{0,2r-s,4r-3s\},
```
the exact colors in that band contribute at least $`nF_{s_d}(r)-o(n)`$ pins per color. This follows by summing the inequalities $`\binom{\deg(v)}2\ge 0,\deg(v)-1,2\deg(v)-3`$ across the at most $`s_dn+o(n)`$ active vertices. The general baseline is $`F_1(r)=(2r-1)_+`$ on $`0\le r\le1`$. Every retained pin still has a same-cloud base and the upper bound is $`Qn^2+o(n^2)`$.

Choose any prices $`\lambda_d\ge0`$. The original rank mass assigned to band $`d`$ is $`M_dn^2+o(n^2)`$; adding back the ranks' losses over all colors only changes the count by the edges touching the outliers. Granting each band the whole available negative correction from the rank set yields
```math
 Q\ \ge\ \frac14+\sum_d\left[
  \lambda_d M_d+
  \int_0^1\min\{0,F_{s_d}(r)-F_1(r)-\lambda_d r\}\,dr
 \right].
```
This grant is an inequality, not an assignment: each actual rank belongs to at most one band, and the negative correction for each band can only decrease if all ranks are granted to it. The approximation is by Riemann sums of fixed continuous piecewise linear functions. One can also price several bands together by using the largest active weight among them and their total edge mass.

## Consequences

* **Four equally weighted centers with an exclusive length.** Here $`Q=1/4`$, so there is no surplus above the baseline available. An exclusive band has $`s_d=1/2`$, $`M_d=1/16`$. The rank prefix $`r\le1/4`$ carries just $`1/32`$; choose any small fixed $`\epsilon>0`$ so the prefix $`r\le1/4+\epsilon`$ still carries less than $`1/16`$. The band must use positive edge mass above that threshold, where $`F_{1/2}-F_1`$ is bounded below by a positive constant. Since $`r\le1`$, it must thus pay a positive pin surplus, a contradiction. This direct argument only assumes the coarse matching condition and does not require axial diffuseness or a model for first-order offsets.
* **Three equally weighted centers with distinct lengths.** Here the cross bands together have mass $`1/3`$ and active weight $`2/3`$. Take price $`1/2`$ for their union. The negative correction is supported on $`[0,4/9]`$, an integral of $`-1/27`$, so $`Q\ge1/4+1/6-1/27=41/108>1/3`$, again impossible. This recovers the balanced case of the earlier [three exclusive bands obstruction](three-band-certificate.md) with a short analytic bound. It is not a replacement for the earlier arbitrary-weight certificate.

Neither inequality forces the full [Erdős #217](https://www.erdosproblems.com/217) into a finite coarse profile. Coarse profiles with high coincidence weights or with strong concentration can pass these tests.
