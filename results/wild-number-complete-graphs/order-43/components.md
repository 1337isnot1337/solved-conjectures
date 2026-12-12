# Bounding the component charge at order 43

We use the [layout and charge](README.md) from the theorem. This part computes $`P\le\Pr(Z)`$ and $`D\ge\mathbb E[1_Z\Delta]`$. The [checker](verify_43.py) imports the elementary [matching recursions](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/one-extra/piece-moments/check.py), the [grouping operations](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/absorption/marked_components.py) and the [avoidance calculation](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/absorption/avoidance.cpp) from the pinned wild-number project. We detail the inputs and the additional inequalities.

## Avoidance in a region

For a region of $`q`$ ordinary vertices with $`v`$ members of $`H`$ inside, let $`U_q(v)`$ bound above the probability that a uniform triple partition avoids those members. For $`q=43`$ allow a uniformly reserved singleton instead, and use the lower probability bound at $`v=m`$ for $`P`$.

These are exactly the [inclusion-exclusion bounds](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/absorption/conditioned.md) with [pair incidence](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/subdivision-loss.md) and the disjointness spectrum described below. We use the full design interval $`[301,903]`$ in every call. To make the role of the tables precise, at depth $`i`$ in a truncation the next subtraction uses the sum over forbidden triples of the child value after deleting that triple, multiplied by

```math
\frac{\lfloor q/3\rfloor}{(i+1)\binom q3}.
```

Start with terminal value one and subtract from one at each step. This generates the truncated alternating sum of the probabilities of disjoint specified blocks, with the factorial for their order. Odd depths give lower bounds and even depths upper bounds. The mean child count is the number of ordered disjoint pairs divided by $`v`$ when $`v>0`$. Affine bounds used with this mean are checked on every possible child count. Depths through ten suffice here.

The labelled triples have degree 63 at each vertex and degree three at each pair. Indeed for a pair, either its own colour supplies the third point as root mate, or one of the two colours matching its points to $`z`$ supplies the other edge. Thus with $`a=43-q`$ removed points the labelled count is between

```math
L=\max\left(0,W-63a+2\binom a2,q\max(0,q-22)\right),
\qquad
R=\min\left(\binom q2,W-63a+3\binom a2\right).
```

For the first two binomial bounds use inclusion-exclusion on the removed points, whose internal labelled triples number at most $`\binom a2`$. For the other lower bound each of the $`q`$ root mates in the region has at least $`q-22`$ ordinary matching edges inside it. Since multiplicities are at most three and the global label excess is $`W-m`$, restrict the exterior counts to

```math
\max(0,\lceil L/3\rceil,L-W+m,m-63a)
\le v\le
\min\left(\binom q3,R,m-\lceil(W-R)/3\rceil\right).
```

Write $`A_i`$ for the largest upper bound over these counts at $`q=3i`$, with $`A_0=1`$. A count ruled out by inconsistent bounds can be discarded. We also use the upper concave hull of $`(v,U_q(v))`$ on this interval.

For completeness, the stronger mean bounds in the cited program can be seen directly. In a region with $`v`$ triples let $`G=\sum g_e^2`$ for their pair degrees. At least $`L`$ pairs occur, since each labelled triple uses three pairs and a pair has at most three labels. Hence $`G\le12v-3L`$ by $`g^2\le4g-3`$ for $`1\le g\le3`$. For the point-pair incidence matrix $`M`$, we have $`Mg=2d`$ for vertex degrees $`d`$, and $`MM^\mathsf{T}=(q-2)I+\mathbf 1\mathbf 1^\mathsf{T}`$. Separating the constant part of $`g`$ gives $`4\sum d_i^2\le(q-2)G+18v^2/(q-1)`$. Together with the disjoint-pair identity below, this gives the pair-incidence bounds. The elementary square-sum extrema in the program follow by equalizing entries for the minimum and moving entries to the endpoints for the maximum.

For $`q\ge6`$ the disjointness matrix on triples has degree $`\binom{q-3}3`$ and its nonconstant eigenvalues are between $`-\binom{q-4}2`$ and $`q-5`$. Indeed filter the functions on triples by the spans of indicators of containing a specified $`i`$-set, $`0\le i\le3`$. These spans are nested by summing extensions. The image of such an indicator is $`\binom{q-3-i}{3-i}`$ times the indicator of avoiding that set. Inclusion-exclusion makes the induced operator on each successive quotient scalar with sign $`(-1)^i`$ times that coefficient. Apply these bounds to the indicator of the $`v`$ triples after removing its mean. This proves the additional quadratic bounds used by the design option.

## Which components to count

On $`Z`$ a connected component with just one triple and $`z`$ is impossible. Omit these throughout. After the removal of the special edge when applicable, count components with fewer than seven blocks once, those with seven at half weight and larger components at zero. This counts at least $`k-1`$ for $`k`$ components, because at most one can exceed half and at most two can attain half. Double this rule in the special colour.

In a nonspecial colour omit any source of one, two or three blocks. When omitting that source, also count components in its complement by the same half-size rule relative to the remaining number of blocks. If $`k=2`$ the source is easy. If $`k\ge3`$ its complement has at least two components, so this second count restores at least the one omitted unit. Hence this prescription dominates $`\Delta`$ on $`Z`$.

A main term has as its support the free blocks of the chosen component. A correction term has the blocks of both the small source and the chosen component in its complement. Thus support size $`j`$ ranges from 2 through 8. Off $`Z`$ we still enumerate these nonnegative terms, keeping the stated omissions.

## The matching chart

Plant $`s=0,1,2`$ prescribed disjoint forbidden triples as blocks. For $`s=1,2`$ their joint probabilities of appearing are

```math
p_1=\frac{14}{\binom{43}3},\qquad
p_2=p_1\frac{13}{\binom{40}3}.
```

For a fixed colour record the numbers of edges between and inside the groups consisting of $`z`$ and the planted triples. This is the signature. Choosing $`x`$ uniformly from the unused points then determines which group, if any, supplies its partner. A group with $`h`$ unpaired ends supplies exactly $`h`$ such choices. Contract groups already joined, removing $`zx`$ in the special case. Record for each remaining group its unpaired ends, its number of planted triples and whether it contains $`z`$ or $`x`$.

The remaining unplanted triples are exchangeable. With $`h`$ distinguished ends and $`b`$ unplanted triples the number of completions equals the number of injections of the $`h`$ ends into $`3b`$ slots times the number of pairings of the remaining slots. Impossible parities and capacities give zero. The connected count follows by subtracting the cases of a proper component containing the first group, or the first triple if no group remains. For each such choice multiply its connected count by the completion count of the complement and the binomial choice of unplanted triples. This counts every disconnected pairing once.

`components` in the checker chooses the groups and unplanted triples in a main component and, for a small source, in a second component. It uses a connected count for each specified component, an unrestricted completion count for the rest, and divides by the unrestricted count before those choices. A uniform assignment of the unexposed vertices to slots induces the uniform pairing used here, since every assignment of the exposed partners and every residual pairing have the same number of preimages.

Denote the resulting conditional expected weight for support size $`j`$ with $`h`$ planted triples inside by $`R_s(j,h)`$, indexed also by the signature. Let $`M_j=43R_0(j,0)`$. For one planted triple its type $`a=(a_0,a_1)`$ records whether it contains the root mate and whether it contains an ordinary edge of the colour. Summing over all planted triples and colours, the four populations are

```math
n_{11}=W,\qquad n_{10}=n_{01}=u=3m-W,\qquad n_{00}=v_0=37m+W .
```

Indeed each triple has three colours of each kind and their overlap counts its labels. Thus

```math
I_j=p_1\sum_a n_a R_1(j,1;a),\qquad
O_j=p_1\sum_a n_a R_1(j,0;a)
```

are the weight sums of inside and outside forbidden-block hits.

## Joint inequalities for two planted triples

For ordered disjoint $`H`$ members and a colour write $`a,b`$ for their types and $`r`$ for the number of matching edges between them. The following table bounds the sums over these ordered triples of data. In the table $`[E]`$ denotes the indicator of $`E`$, and $`01`$ abbreviates $`(0,1)`$, with like notation for the other types.

| Feature | Upper bound on its sum |
| --- | ---: |
| $`1`$ | $`43m(m+8)-9m^2`$ |
| $`[a=00]\binom r2`$ | $`9v_0`$ |
| $`[a=00]\binom r3`$ | $`v_0`$ |
| $`[a=01]r`$ | $`63u`$ |
| $`[a=01]r b_0`$ | $`3u`$ |
| $`[a=01][b=01]`$ | $`38u`$ |
| $`[a=01][b=01]r`$ | $`21u`$ |
| $`[a=10]`$ | $`(m-1)u`$ |
| $`[a=10]r`$ | $`126u`$ |
| $`[a=10]\binom r2`$ | $`3u`$ |
| $`[a=10][b=01]`$ | $`38u`$ |

For the first row, with vertex and pair degrees $`d_i,g_e`$ of the distinct family, the ordered disjoint count is $`m(m-1)-\sum d_i^2+\sum g_e^2`$. This follows by correcting the double subtraction for triples meeting in two points. Use $`\sum d_i=\sum g_e=3m`$, $`g_e\le3`$, and Cauchy's inequality, then multiply by 43.

Fix the first triple and colour. Types $`00,01,10`$ respectively leave three, one and two partners outside the triple and the root. Choosing one, two or three of those partners to belong to the second triple gives at most 63, three or one choices for that triple. A required root mate supplies one further prescribed point. Also for $`a=01`$ or $`10`$ just 19 ordinary matching edges avoid the first triple. For each such edge at most two triples of type $`01`$ can contain it, since the triple formed with the root mate already uses one of the three pair incidences. These observations give all but the seventh row.

For that row fix a colour $`c`$, writing $`c(y)`$ for a partner. Let $`h_y`$ count its type $`01`$ triples with lone point $`y`$ outside the internal edge. Then $`\sum h_y\le42`$ by the same pair argument. Two such triples with a cross edge have partnered lone points. Even ignoring disjointness their count is at most

```math
\sum_y h_y h_{c(y)}\le\frac12\left(\sum_y h_y\right)^2\le21\sum_y h_y,
```

by grouping the terms in matching pairs, setting unused counts to zero. Summation over colours gives the row.

Three further features $`43a_0-3`$, $`43a_1-3`$ and $`43r-9`$ have sum zero, since a fixed ordered pair has three root incidences, three internal edges in the first triple and nine cross edges. Let $`f`$ be the 14 features in this order, and $`p(m)`$ their displayed bounds followed by three zeros.

For each $`3\le j\le8`$ the stored row $`\lambda_j`$ of `PRICES`, divided by $`10^{10}`$, is checked to have its first eleven entries nonnegative and to satisfy

```math
R_2(j,2;a,b,r)\le
\lambda_j\cdot\frac{f(a,b,r)+f(b,a,r)}2
```

for each of the 24 possible signatures. Reversing the two triples preserves the population. Therefore $`Q_j=p_2\lambda_j\cdot p(m)`$ bounds the weight sum of ordered pairs of hits inside. The fitted prices are only witnesses to these rational inequalities.

## Removing the inside hits

For $`h`$ hits among $`j`$ blocks both $`h/j`$ and $`h-\binom h2`$ are at most $`[h>0]`$. Thus at least $`L_j=\max(I_j/j,I_j-Q_j/2)`$ of the mass is removed, using just $`I_2/2`$ at $`j=2`$.

Conditional on the selected support, the singleton, and the partition inside the support, the remaining $`q=3(14-j)`$ points are partitioned uniformly. No connectivity condition has been imposed on that remainder. A specified exterior triple is a block with probability $`1/\binom{q-1}2`$. The total first moment of its region's distinct count is therefore $`O_j\binom{q-1}2`$.

Remove exactly $`L_j`$ of the mass hit inside, allowing fractional removal. The remaining mass $`M_j-L_j`$ has count moment at least $`O_j\binom{q-1}2-v_{\max}L_j`$, where $`v_{\max}`$ is the largest admissible exterior count. For every affine upper bound of nonpositive slope on $`U_q`$, apply it to these mass and moment bounds. Take the best of the descending hull lines and the constant $`A_{14-j}`$. This still upper-bounds the contribution on $`Z`$, since any additional surviving hit mass has nonnegative cost. Summing over $`j`$ gives $`D`$.
