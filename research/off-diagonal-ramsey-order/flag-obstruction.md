# A large independent set in every sufficiently long ordered flag stream

Let $q$ be a prime power and put $\sigma=\log q$, $Y=\log\sigma$. For large $q$, consider any ordered list of $N$ incident point–hyperplane pairs in $\mathrm{PG}(d,q)$, $d\ge2$ fixed. Denote a pair by $(a_i,H_i)$ and join $i<j$ exactly when $a_i\in H_j$ and $a_j\notin H_i$. Repetitions are allowed. This is the ordered flag graph of [Bradač, Section 2.5](https://arxiv.org/abs/2605.28793v3).

**Theorem.** If $N\ge q^d\sqrt{\sigma}$, the independence number is at least

```math
 c_d\max\{q\sigma Y,\ N/q^{d-1}\}.
 \tag{1}
```

There is no random input assumption. The [companion argument](flag-streams.md) matches this up to constants over prime fields. The restriction on the length in the first term matters for the scope of the result.

The main point is to take independent sets at many different scales in one plane. We work backwards. At a step we take groups of positions centered on different lines. A group contributes all its positions. To keep the earlier steps available we thin the chosen lines, controlling how many earlier groups they can spoil. The group sizes form a geometric sequence. Each step contributes order $q\log q$ positions.

## 1. Passing to a plane

For a uniform projective line $L$, keep flags with $a_i\in L$ and $L\not\subseteq H_i$. The probability per flag is at least $c_d q^{1-d}$. Indeed the first probability is $(q+1)/(1+q+\cdots+q^d)$, and conditional on this, the proportion of lines through $a_i$ contained in $H_i$ is $O(1/q)$. The retained positions are independent since $H_i\cap L$ is just $a_i$. This proves the second bound for **all** lengths.

Similarly take a uniform projective plane $\Pi$ and keep flags with $a_i\in\Pi$ and $\Pi\not\subseteq H_i$. The probability is at least $c_d q^{2-d}$. Given that $\Pi$ contains $a_i$, a uniformly chosen other point of $\Pi$ is uniform among ambient points different from $a_i$, so the conditional failure probability is $O(1/q)$. For $d=2$ just take the whole plane. Some choice leaves at least $c_d q^2\sqrt{\sigma}$ flags. Replace each retained $H_i$ by the line $H_i\cap\Pi$. The induced graph is unchanged.

It suffices to work in a plane with a list of length $n\asymp q^2\sqrt{\sigma}$, by shortening it if necessary. We use only that the plane has $v=q^2+q+1$ points and as many lines, every line has $q+1$ points, every point has $q+1$ lines, and distinct points or lines determine a unique line or point respectively. For the line-by-point incidence matrix $A$,

```math
 AA^{\mathsf T}=A^{\mathsf T}A=qI+\mathbf 1\mathbf 1^{\mathsf T}.
 \tag{2}
```

## 2. Removing high multiplicities

Assume the desired bound does not already follow from an independent set of size $q\sigma Y$. All positions with a fixed point are independent, as are all positions with a fixed line. Each point or line therefore has total multiplicity at most $q\sigma Y$.

Let $\mathcal L$ be the lines of multiplicity greater than $q^{.01}$. There are $O(q^{1.99}\sqrt\sigma)$ of them. The mean number through a point is $O(q^{.99}\sqrt\sigma)$. By (2) the number of points lying on at least $q^{.998}$ of the lines is at most

```math
 O(q|\mathcal L|/q^{1.996})=O(q^{.994}\sqrt\sigma).
```

Their total multiplicity is $o(n)$. Select each line of $\mathcal L$ independently with probability $q^{-.998}$. Keep any position on a selected line when no other selected line passes through its point. All such positions are independent, even if several have the same line. Each position on a line of $\mathcal L$ outside the exceptional points has probability at least $c q^{-.998}$ of being kept. There are therefore at most $C q^{.998} q\sigma Y=o(n)$ such positions.

Interchange points and lines for the same argument about points of large multiplicity. Delete all positions with either large multiplicity. The list still has length $\asymp q^2\sqrt\sigma$, and each point and each line now occurs at most $q^{.01}$ times.

## 3. Many groups with no cross incidences

Suppose $M\ge q^{1.9}$ distinct lines each carry a group of $r$ positions, $1\le r\le\sigma$, whose points occur at most $q^{.01}$ times in total per point. In the auxiliary simple graph on these $M$ lines join two when some point of either group lies on the other line. If its average degree is at most $10 r M/q$, then at least

```math
 c_0 q\sigma/r
 \tag{3}
```

groups can be taken independently in the auxiliary graph, for an absolute $c_0>0$. This is a stronger separation than required by the temporal rule.

### Triangle count

Form a $v$-by-$`v`$ zero-one matrix $R$ on the lines and points of the plane, marking the distinct points of each chosen group in its line's row. All other entries are zero. The maximum row and column sums are at most $r$ and $q^{.01}$ respectively. Thus $`\|R\|_{\rm op}\le\sqrt{r q^{.01}}`$ by Cauchy–Schwarz. The symmetric nonnegative matrix

```math
 B=RA^{\mathsf T}+AR^{\mathsf T}
```

dominates the adjacency matrix entrywise after padding with zeros. Put $J=(q+1)\mathbf1\mathbf1^{\mathsf T}/v$ and $P=RJ^{\mathsf T}+JR^{\mathsf T}$. It has rank at most two. Since $`\|A-J\|_{\rm op}=\sqrt q`$ by (2), for all large $q$,

```math
 \|B\|_{\rm op}+\|P\|_{\rm op}\le q^{1.02},\qquad
 \|B-P\|_{\rm op}\le q^{.52}.
```

The sum of entries of $RA^{\mathsf T}$ is at most $v r(q+1)$ and each entry is at most $r$. Hence $\mathop{\mathrm{tr}} B^2\le 4v r^2(q+1)$. By expanding just one factor of $B^3$,

```math
 \begin{aligned}
 6\,\#\{\text{triangles}\}
 &\le \mathop{\mathrm{tr}} B^3
 \\ &\le \|B-P\|_{\rm op}\mathop{\mathrm{tr}} B^2+
  2\|P\|_{\rm op}\|B\|_{\rm op}^2
 \le q^{3.55}.
 \end{aligned}
 \tag{4}
```

The first trace bound on the second line uses the positivity of $B^2$, the other uses an orthonormal eigenbasis of $P$.

### Sparse selection

Take $D=10rM/q$ and $u=q^{.04}$. Select vertices independently with probability $u/D<1$. Write $m=Mu/D$ for the expected number selected. Their expected degree sum in the induced graph is at most $mu$. The expected number of surviving triangles divided by $m$ is at most

```math
 \frac{q^{3.55}u^2}{MD^2}=o(1),
```

since $MD^2\ge100 q^{3.7}$. Removing all vertices of induced degree greater than $4u$ and one vertex per surviving triangle leaves at least $m/2$ vertices for some outcome.

For completeness, the needed triangle-free estimate is the classical logarithmic independence bound of [Ajtai, Komlós and Szemerédi](https://doi.org/10.1016/0097-3165(80)90030-8). We give the short argument using Alon's uniform-independent-set method, as in [OpenAI, Lemma 7.2](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/paper.pdf). See also the stronger [average-size estimates of Davies, Jenssen, Perkins and Roberts](https://arxiv.org/abs/1606.01043). In a triangle-free graph of maximum degree at most $D_0=4u$ take a uniform independent set $I$. For each vertex $v_0$ condition on $I$ outside its closed neighborhood. If $a$ neighbors remain available, there are $1+2^a$ completions, one using $v_0$ and the others using subsets of those neighbors. The two conditional expectations of $`\mathbf1_{\{v_0\in I\}}`$ and $|N(v_0)\cap I|$ are $1/(1+2^a)$ and $a2^{a-1}/(1+2^a)$. The first multiplied by $D_0$ plus the second is at least $c\log D_0$, by splitting at $a=(\log_2 D_0)/2$. Sum over the vertices and use that each selected vertex is counted by at most $D_0$ neighbors. Thus some independent set has size at least $c' m\log u/u$, proving (3).

## 4. Backwards selection at many scales

Take

```math
 m=\left\lfloor\frac{Y}{4\log2}\right\rfloor,\qquad
 r_i=2^{m-i}\quad (1\le i\le m).
```

Split the list into $m$ consecutive intervals of as equal lengths as possible. Number them from **last to first**. In interval $i$ fix one group of $r_i$ positions for every line occurring at least $r_i$ times there. At most $v r_i=O(q^2\sigma^{1/4})$ positions are on other lines, while the interval has length $\gg q^2\sqrt\sigma/Y$. By the line multiplicity bound the number of groups in each family is at least $q^{1.98}$ for large $q$.

Process $i=1,\ldots,m$. Each as yet unprocessed family $h$ has a current list of $M_h$ groups whose points avoid every line selected at a processed step. Initially these are the full lists. We will maintain $M_h\ge q^{1.9}$. Fix a sufficiently small absolute $\gamma>0$ with $\gamma<c_0/2$. At step $i$ we select at least $\gamma q\sigma/(4r_i)$ groups independently in the sense of Section 3. For each future list $h>i$ we require

```math
 M_h^{\rm new}\ge
 \frac12 M_h\exp\left(-4\gamma \sigma r_h/r_i\right).
 \tag{5}
```

Indeed, for each fixed $h$, $\sum_{i<h}r_h/r_i<1$. Thus (5) implies $M_h\ge q^{1.98}2^{-m}e^{-4\gamma\sigma}\ge q^{1.9}$ throughout, taking $\gamma<.01$.

To carry out the step, for each $h\ge i$ put weight $w_x$ at point $x$ equal to its number of occurrences in the surviving groups of family $h$. The total weight is $r_hM_h$ and the weights are at most $q^{.01}$. Exclude from the choice of lines **at step $i$ only** all lines with weight sum greater than $2r_hM_h/q$ for any $h\ge i$. By (2) their number for each $h$ is at most

```math
 \frac{q^3\sum_x w_x^2}{(r_hM_h)^2}
 \le q^{3.01}/(r_hM_h)\le q^{1.11}.
```

Hence there are $M=(1-o(1))M_i$ remaining choices. For $h=i$ the weight bound shows the number of directed group-to-line hits into each such line is at most $2 r_i M_i/q$. Every auxiliary edge gives at least one directed hit, so the average degree is at most $4r_i M_i/q\le10r_i M/q$. Use (3) and take an independent list of exactly $L=\lfloor\gamma q\sigma/r_i\rfloor$ groups.

Thin this list by keeping each group independently with probability $1/2$. With probability $1-o(1)$ at least $\gamma q\sigma/(4r_i)$ survive. For $h>i$ let $d_G$ count how many of the $L$ lines meet a point of a surviving candidate group $G$ in family $h$, before thinning. Then

```math
 \sum_G d_G\le 2Lr_h M_h/q,\qquad
 \mathbb E M_h^{\rm new}=\sum_G 2^{-d_G}
 \ge M_h\exp(-2\gamma\sigma r_h/r_i)
```

by convexity. Changing one thinning decision affects at most $(q+1)q^{.01}$ candidate groups in $h$. By the bounded differences inequality the chance of falling below half this expectation is at most

```math
 \exp\left(-\frac{(\mathbb E M_h^{\rm new})^2}
 {2L(q+1)^2 q^{.02}}\right)=o(1/m).
```

For example the expectation is at least $q^{1.9-2\gamma}$, whereas the denominator is $O(q^{3.02}\sigma)$. Hence one choice satisfies (5) for all remaining families as well as the desired count at $i$. This proves the induction.

Within each step the selected positions are independent. Two in the same group have the same line. Two in different selected groups have neither cross incidence. Between steps, the earlier position's point avoids the later position's line by construction. Thus their union is independent. Each step contributes at least $\gamma q\sigma/4$ positions, giving (1).
