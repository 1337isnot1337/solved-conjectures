# Covering sumsets by extending partial labels

**Research on [issue #1376](https://github.com/1337isnot1337/solved-conjectures/issues/1376).** The conjecture remains open in this note. We give a sufficient dimension bound, construct a lower bound even at small doubling, and isolate the loss in a general upper bound. See [source and prior work](PRIOR-ART.md).

The [restricted covering theorem](LOCAL.md) gives the conjectured cost when many input pairs lie in a fixed relation of degree at most the input size times a polylogarithmic factor. It uses a direct matrix prediction bound.

The [reduction to graphs of functions](TABLES.md) replaces many scales of representation counts by one scale in each table. It applies to elementary abelian groups and groups with boundedly many generators. The necessary table estimate for this approach remains open.

[The Walsh bound](WALSH.md) limits how many tests can be shattered if the choice of inputs has small Fourier norm as a function of the test bits. It gives the optimal order in the affine table model for a range of parameters. Arbitrary witnesses need not be affine.

The [quadratic selection bound](selection/README.md) and [cubic extension](CUBIC.md) control more choices with a subpolynomial loss. For general groups the cubic argument only needs local certificates at the all-ones pattern. We do not know how to produce these certificates for arbitrary witnesses.

## Target

Alon and Pham state the conjecture in [v1, Conjecture 15, p. 17](https://arxiv.org/pdf/2509.02561v1#page=17) and [the author copy, Conjecture 17, p. 19](https://web.math.princeton.edu/~nalon/PDFS/randomss6.pdf#page=19).

Fix a finite abelian group $`G`$ of order $`n`$ and $`1\le s\le n`$. For dyadic $`q=2^\ell\ge 1`$ find families $`\mathcal F_\ell`$ with

```math
\log(1+|\mathcal F_\ell|)=\widetilde O(q),
\qquad
|F|=\widetilde\Omega(qs)\quad (F\in\mathcal F_\ell)
```

such that for every $`s`$-element set $`A`$ with $`|A+A|\le Ks`$, some $`F\in\mathcal F_\ell`$ satisfies $`F\subseteq A+A`$ and $`q\le K`$. All losses hidden here are powers of $`\log(2n)`$.

## A sufficient dimension bound

Write $`r_A(x)=|A\cap(x-A)|`$ for the number of **ordered** representations, with repetition allowed. For $`t\ge 1`$ assign label 0 to missing sums and label 1 wherever $`r_A(x)\ge s/t`$. Assign the symbol $`\star`$ to all other sums.

Let $`d_G(s,t)`$ be the largest size of a set $`T\subseteq G`$ on which these maps realize every binary pattern. A star on $`T`$ cannot count for either value. The following bound would suffice, uniformly over all groups, even if required only for dyadic $`t\le 2s`$.

```math
d_G(s,t)\le C t\log^C(2n). \tag{1}
```

**Proof of the implication.** The [quasipolynomial Sauer–Shelah–Perles lemma of Alon, Hanneke, Holzman and Moran, Theorem 12](https://arxiv.org/pdf/2107.08444v2#page=11) gives a family of total binary maps extending all the partial maps, with log cardinality at most $`O((1+d_G(s,t))\log^2(2n))`$. Here each partial map has some total map agreeing on its entire defined domain, by their Definition 9 and finiteness. For the extension associated to $`A`$ its positive set $`F`$ satisfies

```math
\{x:r_A(x)\ge s/t\}\subseteq F\subseteq A+A. \tag{2}
```

Even one missing group element must stay outside $`F`$.

Partition the positive counts into bands $`s/(2h)\lt r_A(x)\le s/h`$ with dyadic $`1\le h\le s`$. Put $`L=1+\lfloor\log_2 s\rfloor`$. Bands with $`h>2K`$ carry in total at most $`|A+A|s/(2K)\le s^2/2`$ representations. Since the total is $`s^2`$, some band with $`h\le 2K`$ carries at least $`s^2/(2L)`$. This band has at least $`hs/(2L)`$ distinct elements. Use (2) at $`t=2h`$.

In advance, for every dyadic $`h\le s`$ put the positive sets of these extensions with size at least $`hs/(2L)`$ into the level with $`q=\max(1,h/2)`$. The selected band ensures a surviving set at $`q\le K`$. At each level we combined at most two families with $`t\le 4q`$. Thus (1) would give both required bounds. This argument only proves sufficiency.

## How large must the dimension be?

For every pair of integers $`b,m\ge 1`$ one can shatter $`bm`$ sums at $`t=b`$ using sets of size $`s=b2^m`$ with $`|A+A|\le(b+1)s`$. This shows that a logarithmic loss in (1) can be necessary even for sets with doubling controlled by the threshold parameter.

Take

```math
G=(\mathbb Z/(2b^2)\mathbb Z)^2\times\mathbb F_2^{m+1},
\qquad p_i=(i,i^2)\quad(0\le i\lt b).
```

The equation $`p_u+p_v=2p_i`$ forces $`u=v=i`$. Both coordinates lift without wrap and $`u+v=2i`$ and $`u^2+v^2=2i^2`$ give $`(u-v)^2=0`$. Let $`e_j`$ denote the standard basis vectors in $`\mathbb F_2^m`$. Use the $`bm`$ test sums $`(2p_i,e_j,0)`$.

Given any prescribed bits $`a_{ij}`$, take $`A`$ to be the union over $`i`$ of the fibers

```math
\{p_i\}\times W_i,\qquad
W_i=\{(z,\sum_{j=1}^m (1-a_{ij})z_j):z\in\mathbb F_2^m\}.
```

Only the $`i`$-th fiber can represent the indicated test sum. Its last coordinates form a subgroup of size $`2^m`$, in which every element has exactly $`2^m`$ ordered representations. Membership of $`(e_j,0)`$ is equivalent to $`a_{ij}=1`$. Hence the counts are exactly $`0`$ and $`s/b`$ as prescribed. There are at most $`b(b+1)/2`$ unordered pairs of fibers, each contributing at most $`2^{m+1}`$ sums, as claimed. Taking $`m\ge\log_2(2b)`$ gives $`bm=\Omega(b\log n)`$. This lower bound concerns (1). It need not lower-bound the size of an optimal family in the original question.

## What the spectral argument loses

If $`T`$ is shattered, choose signs $`\epsilon_x`$ independently and uniformly on $`T`$. Select a witness $`A`$ realizing 1 for the positive signs and 0 for the negative signs. Put $`v=1_A/\sqrt s`$ and $`(P_x v)(y)=v(x-y)`$. Then

```math
\frac{|\{x:\epsilon_x=1\}|}{t}
\le \left\langle v,\sum_{x\in T}\epsilon_xP_x v\right\rangle
\le \max_{\chi\in\widehat G}\left|\sum_{x\in T}\epsilon_x\chi(x)\right|.
```

The signed sum of reflections first inverts the input and then convolves by the signed indicator. Inversion is an isometry. Each complex character sum has tail at most $`4\exp(-u^2/(4|T|))`$ at magnitude $`u`$, by bounding its two real components. Integrating the union bound capped at one gives expectation $`O(\sqrt{|T|\log(2n)})`$. The left side has expectation $`|T|/(2t)`$, yielding $`d_G(s,t)=O(t^2\log(2n))`$. This reproduces the quadratic loss in the Fourier approach to Theorem 6. The operator norm forgets the exact disjointness $`A\cap(x-A)=\varnothing`$ at every negative sign.

[The finite check](check.py) exercises the shattering construction and band selection. Run `python3 check.py` from this directory.
