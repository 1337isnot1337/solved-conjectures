# Limiting color distributions of linear systems on integer intervals

## The theorem

Fix a number $`r`$ of colors. Let $`A`$ be any integer matrix with $`t\ge1`$ columns. For an $`r`$-coloring $`c`$ of $`[N]=\{1,\ldots,N\}`$, choose an ordered solution of $`Ax=0`$ in $`[N]^t`$ uniformly. Record the distribution of

```math
 (c(x_1),\ldots,c(x_t)).
```

Keep repeated coordinates. Use the zero vector of frequencies if there are no solutions. One can do this for a finite list of matrices, with **the same coloring** for all of them. Call the concatenated vector the profile, and write $`K_N`$ for the set of all such profiles.

A **template** consists of positive integers $`q,L`$ and a table of colors indexed by a residue modulo $`q`$ and one of the $`L`$ equal subintervals of $`(0,1]`$, open on the left and closed on the right. It colors $`x\in[N]`$ using $`x\bmod q`$ and the subinterval containing $`x/N`$. Write this color as $`C(x\bmod q,x/N)`$.

**Theorem.** Every template has a limiting profile. Let $`K`$ be the closure of the set of these limits, over all finite tables. Then

```math
 d_{\mathrm H}(K_N,K)\longrightarrow0 ,
```

where $`d_{\mathrm H}`$ is Hausdorff distance for the maximum norm. In particular every continuous function of the profile has convergent minimum and maximum, obtained in the limit by taking the infimum and supremum over template limits.

This includes systems that force proportional coordinates and systems which are not translation invariant. There is no distinctness condition or rank restriction.

**The Costello–Elvin question.** Take one row of coefficients, two colors and the sum of the two constant-word frequencies. Its minimum is precisely the minimum monochromatic proportion in [(2)–(5) and the remark following Lemma 2 in the preprint](https://arxiv.org/pdf/2103.03350v2) and [the journal remark on p. 285](https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2023/0014/0003/JOC-2023-0014-0003-a001.pdf#page=5). Thus the expected limit exists. The theorem gives a variational formula. It makes no assertion that one finite table attains the infimum or that the minimum agrees with the random-coloring value.

## 1. Template limits

For one system let $`d=\dim_{\mathbb R}\ker A`$. Choose an integral basis of $`\ker A\cap\mathbb Z^t`$, which spans the real kernel by rational elimination. Write its column matrix as $`B`$, with coordinate forms $`\ell_1,\ldots,\ell_t`$ on $`\mathbb Z^d`$. Every integer solution has a unique parameter $`z\in\mathbb Z^d`$, with $`x=Bz`$. The solution region at scale one is the polytope

```math
 P=\{y\in\mathbb R^d:0<\ell_j(y)\le1\ \text{for all }j\}.
```

Boundedness follows from injectivity of $`B`$. If $`P`$ is empty we omit this system and append zeros at the end. Otherwise $`d\ge1`$, all forms are nonzero and $`P`$ has positive volume by scaling a feasible point slightly toward zero. The count of all solutions is $`(\mathrm{vol}(P)+o(1))N^d`$.

For a fixed template the limiting frequency of a word $`w\in[r]^t`$ is

```math
 \frac{1}{q^d\,\mathrm{vol}(P)}
 \sum_{a\in(\mathbb Z/q\mathbb Z)^d}
 \int_P
 \prod_{j=1}^t
 \mathbf{1}_{C(\ell_j(a),\,\ell_j(y))=w_j}\,dy .
 \tag{1}
```

Indeed $`z/N`$ on each residue class gives a Riemann sum and the boundaries are contained in finitely many hyperplanes. Formula (1) involves only rational polytope volumes. It uses residues of the **lattice parameters**. Counting every solution of the original congruence modulo $`q`$ could include residues with no integral lift.

## 2. The step for nonproportional forms

We use the following [transfer lemma](TRANSFER.md), proved there using the [orbit calculation](ORBITS.md).

Take finitely many tests. In one test choose nonzero integral linear forms $`g_1,\ldots,g_m`$ on $`\mathbb Z^d`$, pairwise nonproportional over $`\mathbb Q`$, a bounded convex polytope $`R`$ on which $`0<g_i\le1`$, and any restriction on $`z\bmod b`$ for a fixed integer $`b\ge1`$. With colors from a fixed finite alphabet, count an assigned word on the values $`g_i(z)`$ for $`z\in NR\cap\mathbb Z^d`$ obeying the restriction. Normalize by $`N^d`$. The dimension and other data can differ between tests. A one-form test is allowed.

For any $`\eta>0`$, along any sequence of colored intervals with $`N\to\infty`$ there is a subsequence and **one** template whose limiting test values differ from the corresponding subsequence values by at most $`\eta`$ for all sufficiently large members of the subsequence.

We reduce the general case to a fixed finite list of these tests. For example, when two coordinates are $`u,2u`$, we must retain the dependence between their colors.

## 3. Recording colors of multiples together

For each system group the forms $`\ell_j`$ by rational proportionality. Within each group write

```math
 \ell_j=t_j h_{\nu(j)}
```

with $`h_\nu`$ primitive integral and $`t_j`$ a positive integer. Consistent signs are possible since $`P`$ is nonempty. Distinct representatives are nonproportional. Use the finite set $`S`$ of primes dividing any $`t_j`$ over the whole list of systems. Write $`b=\prod_{p\in S}p`$. Empty products are one.

Choose an integer $`T\ge1`$. Discard parameters with $`p^T\mid h_\nu(z)`$ for some $`p\in S`$ and some group. The discarded fraction of solutions has limsup at most

```math
 \#\{\text{groups in this system}\}\sum_{p\in S}p^{-T}.
 \tag{2}
```

In fact $`h_\nu`$ is onto modulo $`p^T`$, so the single-condition proportion tends to $`p^{-T}`$ by residue counting in $`P`$. This holds for every coloring, including every template.

Write $`M_p=\max_j v_p(t_j)`$ over the whole list, and let

```math
 \mathcal D=\left\{\prod_{p\in S}p^{e_p}:0\le e_p\lt T+M_p\right\}.
```

Color each $`u\in[N]`$ by a vector $`c^*(u)\in[r]^{\mathcal D}`$ whose component at $`a`$ is $`c(au)`$ when $`au\le N`$, and color 1 otherwise. We only query components lying in range.

Fix the values $`d_\nu=\prod_{p\in S} p^{v_p(h_\nu(z))}`$ on the retained parameters. There are only finitely many choices. Use a basis matrix $`J`$ for the full-rank sublattice

```math
 \{z\in\mathbb Z^d:d_\nu\mid h_\nu(z)\ \text{for every }\nu\}.
```

In the new coordinates $`z=Jy`$, the forms

```math
 g_\nu(y)=h_\nu(Jy)/d_\nu
```

are integral and pairwise nonproportional. The region is $`J^{-1}P`$ at scale one. The prescribed $`d_\nu`$ are exact precisely when $`\gcd(g_\nu(y),b)=1`$ for every $`\nu`$, a condition on $`y\bmod b`$. Each $`g_\nu`$ takes values in $`(0,1]`$ on the scaled-down region. We have

```math
 c(\ell_j(Jy))=c^*(g_{\nu(j)}(y))_{\,t_j d_{\nu(j)}}.
 \tag{3}
```

Thus every retained word count divided by $`N^d`$ is a finite sum of test values for the vector coloring. Use all full vector words giving the required components. There is no multiplicity factor from the lattice change because the parametrization is bijective. The transformed volume already accounts for the index.

Apply Section 2 simultaneously to all these tests. Write $`C^*(u\bmod q,u/N)`$ for the resulting vector template. To decode a scalar template at $`x`$, take $`a=\prod_{p\in S}p^{v_p(x)}`$. Use color 1 if $`a\notin\mathcal D`$. Otherwise use

```math
 C^*((x/a)\bmod q,\,(x/N)/a)_{a}.
 \tag{4}
```

This really is a finite table. The residue of $`x`$ modulo $`q\prod_{p\in S}p^{T+M_p}`$ determines whether $`a`$ is allowed, its value in that case and the residue of $`x/a`$ modulo $`q`$. The breakpoints in $`x/N`$ are rational, so a common equal subdivision works. For retained parameters the $`S`$-part of $`\ell_j(Jy)`$ is exactly $`t_jd_{\nu(j)}`$. Hence (3) holds with the decoded template on the left and the chosen vector template on the right, even if the latter has arbitrary unused components.

## 4. Conclusion

Given a tolerance, first make both discarded fractions in (2) small, for the original colorings and any decoding. With $`T`$ fixed the number of tests is finite. Choose their tolerance small enough to sum their errors and divide by the finitely many positive volumes in (1). The total solution counts divided by $`N^d`$ tend to these volumes independently of the coloring. Equations (3) and (4) now give a single scalar template approximating every profile coordinate along a subsequence to within the given tolerance.

Consequently $`\sup_{v\in K_N}\mathrm{dist}(v,K)\to0`$, since a sequence violating this would have a subsequence approximated to less than the alleged gap. Conversely $`K`$ is compact. For any positive tolerance take a finite net in it made of template limits, using density. Each of the finitely many tables gives its own limit along **all** $`N`$, by (1). Thus $`\sup_{v\in K}\mathrm{dist}(v,K_N)\to0`$ as well. This proves the theorem, including the assertion about extrema by uniform continuity on the ambient cube.

[Transfer lemma](TRANSFER.md) · [Orbit calculation](ORBITS.md) · [Source and proof audit](AUDIT.md)
