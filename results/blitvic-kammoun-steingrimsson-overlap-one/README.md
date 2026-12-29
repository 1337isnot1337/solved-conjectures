# Hankel positivity for overlap-one permutation packings

**Partial results for [Blitvić, Kammoun and Steingrímsson, Part II, Conjecture 10.6](https://arxiv.org/pdf/2611.12829v1#page=44).** Fix a pattern of length $K$. Let $M_n$ count the permutations with $n+1$ prescribed occurrences starting at $1,1+(K-1),\ldots,1+n(K-1)$, allowing additional occurrences. The question asks whether $M_n$ is the $`n`$th moment of one probability measure on the nonnegative real axis for all $n\ge0$.

Here are the conclusions for patterns whose two endpoints are internal in value and differ by $c\ge3$. These are the cases left by the primary paper.

* [The six-letter theorem](SIX.md) proves the assertion from the first occurrence when the length is six and the endpoints are 2 and 5 in either order. The law is unique. This and the primary paper cover every pattern of length at most six. The proof uses a [positive third-order transfer](TRANSFER.md) and [bounds for its potential](SPEED.md). [Source and audit](SIX-AUDIT.md) · [Exact checks](check_six.py)
* [The range theorem](FROM-ZERO.md) proves the conjectured property **from the first occurrence** provided $`K-1-c\ge Cc^3\log^2(2c)`$ for an absolute constant $C$. This settles each fixed gap for all sufficiently long patterns. No numerical threshold is claimed. The proof uses a [determinant with nonnegative spectrum](KERNEL.md), a [uniform contour estimate](UNIFORM.md) and [coefficient bounds](COEFFICIENTS.md).
* [A positive recurrence](ROWS.md) proves a quantitative ratio inequality from the start. In particular every two-by-two minor of the infinite Hankel matrix is strictly positive.
* [The Hankel theorem](TAIL.md) gives a constant $\epsilon>0$ depending on the pattern such that **every** minor of $`(M_{n+i+j})_{i,j\ge0}`$ of order at most $\epsilon n$ is strictly positive for sufficiently large $n$.
* For an explicit range including $K-1\ge3c$, a whole tail of the sequence has a positive representing measure. This uses [a contour argument](CONTOUR.md) and [Zixuan He's leading asymptotic](https://worldresearchstate.com/research/papers/WRS-P002432/v/1/paper.pdf#page=4). The measure need only reproduce the tail after reindexing. The full conjecture remains open outside the ranges proved here and in the primary paper.

**Lean status:** none. Written proofs with finite author checks, without independent review.

[Source audit](TAIL-AUDIT.md) · [Range checks](check_range.py) · [Recurrence and tail checks](check_tail.py) · [Earlier recurrence](diagnostics.py) · [Issue #161](https://github.com/1337isnot1337/solved-conjectures/issues/161)

## Ordered integral and earlier recurrence

The calculation below is from the [initial research note](https://github.com/1337isnot1337/solved-conjectures/blob/6df811cf2db3066ff03a58d29b6738dd83edd4f7/research/2026-11-21-blitvic-kammoun-steingrimsson/README.md). Its $N(j)$ equals $M_{j-1}$ for $j\ge1$.

By reversal or value complementation suppose the first endpoint is smaller than the last. Put

```math
a=\pi_1-1,\qquad c=\pi_K-\pi_1,\qquad b=K-\pi_K,\qquad d=K-1=a+b+c.
```

Here `a,b` are nonnegative integers and `c` is a positive integer. This notation is local to this note. There are `1+jd` elements in the poset for `j` prescribed occurrences.

For each occurrence, the chain has `a` elements below its first endpoint, `c-1` elements between its endpoints and `b` elements above its last endpoint. The shared endpoints have labels ordered as `0 < y_0 < ... < y_j < 1`. All nonshared elements belong to only one occurrence. Integrating their ordered labels gives the order-polytope volume

```math
E_j=\int_{0\lt y_0<\cdots\lt y_j<1}
\prod_{i=0}^{j-1}
\frac{y_i^a(y_{i+1}-y_i)^{c-1}(1-y_{i+1})^b}
 {a!\,(c-1)!\,b!}\,dy_0\cdots dy_j.
```

Every linear extension occupies a simplex of volume `1/(1+jd)!`, so

```math
N(j)=(1+jd)!E_j.
```

Consequently, with `H_0(v)=1`,

```math
H_j(v)=\frac{(1-v)^b}{a!b!(c-1)!}
       \int_0^v u^a(v-u)^{c-1}H_{j-1}(u)\,du,
\qquad E_j=\int_0^1 H_j(v)\,dv.
```

For exact computation define integer exponential coefficients by

```math
(b!)^jH_j(v)=\sum_p t_{j,p}\frac{v^p}{p!}.
```

Initially `t_(0,0)=1`. For each old index `p`, put `q=p+a+c`. For `0 <= k <= b`, add

```math
t_{j-1,p}\binom{p+a}{a}(-1)^k\binom bk\frac{(q+k)!}{q!}
```

to `t_(j,q+k)`. Multiplication by `u^a/a!`, followed by `c` integrations and multiplication by `(1-v)^b`, proves this recurrence. Since every occurring degree is at most `jd`, the count is computed with integers as

```math
N(j)=\frac{1}{(b!)^j}
      \sum_p t_{j,p}\frac{(1+jd)!}{(p+1)!}.
```

No floating-point subtraction is used.
