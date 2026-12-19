# Simultaneous binary spanning

This supplies the additive lemma in the [superlinear rank bound](README.md).
All logarithms are binary. We consider sequences with $`d\to\infty`$.
Subsequences and all little-oh estimates refer to this same parameter.

**Lemma.** Let $`U`$ be a binary vector space of dimension $`n\le d`$,
and $`A\subseteq U`$ nonempty. Suppose its uniform probability measure
$`\mu`$ satisfies, with $`c>0`$ fixed,

```math
 \mu(F)\le 2^{-c r}
 \qquad\text{for every affine flat of codimension }r\text{ in }U.
 \tag{1}
```

For any list of $`t=o(d)`$ vectors in $`U`$, one can select
$`o(d)`$ members of $`A`$ so that their pairwise differences span
the whole list. Equivalently, for each fixed $`\varepsilon>0`$
there is a $`\delta>0`$ depending only on $`c,\varepsilon`$
such that lists of length at most $`\delta d`$ cost at most
$`\varepsilon d`$ points for all sufficiently large $`d`$.
Otherwise taking progressively smaller $`\delta`$ would contradict
the sequential statement.

The point is to share generators across the list. An estimate for
the number of summands for one vector, multiplied by $`t`$, could
be too expensive.

## Large coefficients

Use the Fourier transform
$`\widehat\mu(\xi)=\mathbb E_{x\sim\mu}(-1)^{\xi(x)}`$ for
$`\xi\in U^*`$. For each fixed $`\alpha>0`$ there is a fixed
$`b>0`$ such that, for large $`d`$,

```math
 S=\{\xi:|\widehat\mu(\xi)|\ge 2^{-bd}\}
 \quad\text{satisfies}\quad |S|\le 2^{\alpha d}.
 \tag{2}
```

Here is the cited input. The [general approximate-duality lemma of
Ben-Sasson, Lovett and Zewi, Lemma 2.1](https://arxiv.org/pdf/1111.5884v1#page=6),
uses polynomial Freiman–Ruzsa, now a theorem of
[Gowers, Green, Manners and Tao, Theorem 1.2](https://arxiv.org/pdf/2311.05762v2#page=2).
In dimension $`d`$, for any fixed $`\eta>0`$, sufficiently small
$`b>0`$ and large $`d`$, two nonempty sets with absolute mean inner-product
sign at least $`2^{-bd}`$ have subsets of relative sizes at least
$`2^{-\eta d}`$ on which the sign is constant across the product.
Indeed, in that lemma choose $`K=2^{d/h}`$ for a large fixed integer
$`h`$. The logarithmic losses are at most

```math
 O\big(d/h+2^h(bd+1)+h\log(4d)\big).
```

The polynomial exponents are absolute. Choose $`h`$ first, then $`b`$,
then take $`d`$ large. To apply this with $`n\le d`$, use dual bases
and pad both sets with zeros.

If (2) failed, at least half of $`S`$ would have coefficients of the
same sign. Apply the cited input to those frequencies and $`A`$, with
$`0\lt\eta\lt\min(\alpha/4,c\alpha/4)`$. The resulting frequencies
span dimension at least $`\alpha d-1-\eta d`$. The subset of $`A`$
lies in one affine flat of at least this codimension, yet has relative
size at least $`2^{-\eta d}`$, contradicting (1).

## A code for the whole list

Fix any small $`\varepsilon>0`$ and put $`m=\lceil\varepsilon d\rceil`$.
Use (2) with $`\alpha=c\varepsilon/4`$. Choose independent uniform
columns $`a_1,\ldots,a_m\in\mathbb F_2^t`$. With probability tending
to one, every hyperplane through zero misses at least $`m/4`$ columns,
counting repetitions. This follows from a binomial tail bound and a
union bound over fewer than $`2^t`$ such hyperplanes. Call the event
$`E`$.

Independently choose $`m`$ differences $`Z_j=X_j-X'_j`$, each from
two independent draws from $`\mu`$, all draws independent. For fixed
columns take the random tuple

```math
 Y_i=\sum_{j=1}^m (a_j)_i Z_j,\qquad 1\le i\le t.
```

A frequency on $`U^t`$ is a linear map
$`L:\mathbb F_2^t\to U^*`$, taking each basis vector to the
corresponding component frequency. The Fourier coefficient of the
conditional law of $`Y`$ at this frequency is

```math
 w(L)=\prod_{j=1}^m |\widehat\mu(L a_j)|^2 .
```

We show that for some choice of columns the sum of $`w(L)`$ over
all nonzero maps is below one.

**First case.** Suppose $`S\cap\mathrm{im}\,L`$ does not span $`\mathrm{im}\,L`$.
Its span has preimage in a proper subspace. On $`E`$ we get
$`w(L)\le 2^{-bdm/2}`$. Even summed over all $`2^{nt}`$ maps this
bound tends to zero.

**Second case.** Otherwise put $`r=\dim\mathrm{im}\,L\ge1`$. There are at most
$`|S|^r 2^{rt}`$ such maps of rank $`r`$, by choosing an image
basis and the coordinates of all component frequencies.
For one uniform column $`a`$, orthogonality gives

```math
  \mathbb E_a|\widehat\mu(La)|^2
    =\Pr[X-X'\in(\mathrm{im}\,L)^\perp]\le 2^{-cr}.
```

Indeed, condition on $`X'`$ and use (1). Thus by independence the
**unconditional** expected sum over this second class is at most

```math
  \sum_{r=1}^{t} 2^{r(\alpha d+t-cm)}=o(1).
```

By nonnegativity and Markov's inequality we can have $`E`$ and a
second sum below $`1/2`$ at the same time. Fourier inversion then
gives positive probability to every tuple, since the constant
coefficient is one. In particular the prescribed tuple is spanned
by differences of at most $`2m`$ selected members. As this holds for
every fixed $`\varepsilon>0`$, the minimal number is $`o(d)`$.
This proves the lemma.
