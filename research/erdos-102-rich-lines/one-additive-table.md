# A single additive triple table forces a cubic on many lines

Erdős worker 23, 1 December 2026. Partial structural result for [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211).

**Cubic localization.** Let $X,Y,Z$ be three sets of at most $n$ labels in an arbitrary abelian group, injected separately into three disjoint sets of real projective points $A_x,B_y,C_z$. Let $E$ consist of pairs $(x,y)$ such that $z=x+y\in Z$ and the three associated points are collinear. One may restrict $E$ to any subfamily. Fix $H$ and $\delta>0$. Suppose all lines contain at most $H$ of the image points and $|E|\geq\delta n^2$. For all sufficiently large $n$, some geometrically irreducible real plane cubic contains all three points on at least $\kappa n^2$ distinct lines of $E$, for a constant $\kappa>0$ depending only on $H,\delta$.

**Consequence for four-rich lines.** If each of the lines of $E$ contains a fourth point, distinct from the three witnesses, taken from an additional pool of at most $O(n)$ points, then $|E|=o_H(n^2)$ for fixed pool-size constant. This time the fourth point has no algebraic labeling requirement. Indeed, a line cannot meet the irreducible cubic in four distinct points, and the repository's mixed-trisecant bounds give only $o(n^2)$ lines through a triple on any one such cubic and a point off it. This consequence uses the earlier research arguments for [smooth cubics](mixed-smooth-cubic.md) and [singular cubics](mixed-singular-cubics.md). The localization theorem itself is independent of those arguments.

## Reduction and bounded small torsion

We give the uniformity argument by contradiction along a sequence with fixed $H,\delta$ for which the largest cubic line fraction tends to zero. All constants below may depend on these fixed parameters and on fixed auxiliary grid sizes.

First thin to one pair per line and apply the edge-preserving graph Balog–Szemerédi–Gowers theorem, Plünnecke's inequality and Green–Ruzsa exactly as in the [coset-progression extraction](abelian-sum-difference.md). Only the sum labels enter that extraction. We obtain a proper coset progression $P$ of bounded rank $d$, size between fixed positive multiples of $n$, and $E'\subset E\cap(P\times P)$ of size at least $\eta n^2$. Its cell lines are distinct. Write its data as a translate, a finite subgroup $S$, generators $v_i$ and coefficient intervals $[0,L_i-1]$. Padding with singleton intervals makes $d$ constant on a subsequence.

For every fixed prime $p$, the dimensions of $S[p]$ as $\mathbb F_p$-spaces are bounded on this sequence. Otherwise pass to a subsequence of unbounded dimensions. Average the retained-edge indicators over pairs of cosets of $S[p]$ inside the progression: we obtain positive density in two translated copies of $S[p]$. Identify their product with words over $\mathbb F_p^2$. The multidimensional density Hales–Jewett theorem gives a three-dimensional combinatorial subspace. Its three disjoint nonempty variable blocks supply three independent indicator vectors. The cells therefore include $(a+u,b+v)$ for every $u,v$ in the same embedded copy of $\mathbb F_p^3$. This gives a dual 3-net realizing that group. Each mixed pair in the three point classes determines a unique cell, and injectivity together with distinct cell lines excludes an extra class member on that line. Such an abelian group is neither cyclic nor a product of two cyclic groups and falls into none of the nonabelian cases of the characteristic-zero classification. A real realization would also be complex. This proves the bound on $p$-ranks. [Multidimensional density Hales–Jewett, Theorem 1.6](https://arxiv.org/abs/0910.3926) · [Korchmáros–Nagy–Pace, Theorem 1.1](https://arxiv.org/abs/1104.4439)

In particular, for each fixed integer $R$ the quantities $|S[r]|$ for $1\leq r\leq R$ are bounded along the sequence. This follows from the cyclic decomposition of $S$: for a prime power $p^k$ the kernel has size at most $p^{k\dim S[p]}$.

## Counting many triangular grids

Choose a fixed $M>\max(10,3H+3)$. We show that $\gg n^3$ different triples $(a,b,g)$ give complete grids $(a+ig,b+jg)\in E'$ for $0\leq i,j\leq M$, with the sum indices distinct for all $0\leq i+j\leq 2M$.

For a large fixed integer $T$ to be chosen, let $D$ consist of $s+\sum_i u_i v_i$ with $s\in S$ and

```math
 0\leq u_i\leq \left\lfloor (L_i-1)/(4T)\right\rfloor.
```

Properness gives $|D|\geq |P|/(4T)^d$. Multiplication by any $1\leq r\leq2T$ has bounded fibers on $D$: after multiplication the integer coordinates remain between 0 and $L_i-1$, so equality forces all multiplied coefficients equal by properness modulo $S$. The subgroup entries then differ by an element of $S[r]$. Discarding steps of order at most $2T$ costs only $O_T(1)$ elements.

For each remaining step $h\in D$, let $P^+$ use the same progression translate and subgroup but intervals $[-L_i, L_i-1]$. Its size is at most $2^d|P|$, independently of $T$, and it contains $P-uh$ for $0\leq u<T$. As offsets $(x,y)$ vary over $(P^+)^2$, sum the number of retained cells $(x+uh,y+vh)$ for $0\leq u,v<T$. The sum equals $T^2|E'|$: for each $u,v$ each retained pair supplies exactly one pair of offsets. Thus for $\gg n^2$ offsets the fraction of retained cells is at least an absolute-in-$`T`$ positive constant depending on $d,\eta$ and the size bounds for $P$. To see the count, each offset contributes at most $T^2$, and the threshold can be taken as $|E'|/(2(2^d|P|)^2)$.

Choose $T$ large enough for the multidimensional Szemerédi theorem at this fixed density and pattern $[0,M]^2$. Each good offset yields at least one translated grid with local step $1\leq r<T$ and $rM<T$. Hence $g=rh$, $a=x+u_0 h$ and $b=y+v_0 h$ for some $0\leq u_0,v_0<T$. Since the order of $h$ exceeds $2T$, the sum indices $0,\ldots,2M$ along $g$ are distinct. Counting over all $h$ and offsets gives $\gg n^3$ outputs before multiplicity. Each output has bounded multiplicity: choose $r,u_0,v_0$ in bounded ranges, then use the bounded fibers of $h\mapsto rh$ on $D$, after which $x,y$ are determined. This proves the claim. [Multidimensional Szemerédi theorem](https://www.math.uni-hamburg.de/home/schacht/2006/density.pdf)

## One cubic accounts for positive density

For each output the [triangular-grid lemma](two-triangular-grids.md) puts all $M+1$ row points, all $M+1$ column points and all interior sum points on one cubic. Such a cubic must be geometrically irreducible. A union of three complex lines contains at most $3H$ of our real points (a non-real line contains at most one). For a conic plus a real line, at most $H$ points lie on the line. Each of them accounts for at most $M+1$ cells, while only two cells have an extreme sum label. Since $(M+1)^2>H(M+1)+2$, some cell would have three distinct points on the irreducible conic. This is impossible. These cases exhaust the complex factorizations of a real cubic.

The step $g$ belongs to $P-P$, which has size at most $2^d |P|$. The row start $a$ has at most $n$ possibilities, and each pair $(a,g)$ allows at most $n$ column starts. Since there are $\gg n^3$ outputs, a positive fraction of all outputs have a row $(a,g)$ with $\gg n$ distinct column starts. For a fixed such row the cubic is unique: any two distinct irreducible cubics share at most nine points by Bézout and the row already supplies $M+1>9$. This cubic therefore contains $\gg n$ distinct column points $B_b$.

There are only boundedly many irreducible cubics supporting that many column points. Each ten-element subset of the at most $n$ columns can belong to at most one, whereas every such cubic contains a positive multiple of $n^{10}$ ten-element subsets. Consequently one cubic accounts for $\gg n^3$ outputs. From each take the cell $(a+g,b+g)$ and its interior sum point. Any one such cell comes from at most $|P-P|=O(n)$ outputs, since specifying the step determines the starts. Distinct retained cells give distinct lines, proving localization and contradicting the assumed sequence.

## What this leaves

The three-point incidence table of an arbitrary four-rich family is a partial Latin square, since any two points determine the line. The missing step for unrestricted #102 is to detect a positive-density part admitting injective abelian sum labels, or to handle the families with no such part directly. The theorem supplies no assumption-free extraction of labels from planar collinearity.
