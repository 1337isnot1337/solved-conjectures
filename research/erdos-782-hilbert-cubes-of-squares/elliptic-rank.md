# The rank forced by a pair of directions

**Partial theorem.** There is an absolute constant $K$ with the following property. Take any integer square-valued Hilbert-cube presentation of dimension $d\ge3$ and orient its directions positively. For **every** pair of unequal directions $u,v$, set $r=v/u$. Then

```math
d\le K\bigl(1+\mathrm{rank}\,E_r(\mathbb Q)\bigr),
\qquad E_r:\quad y^2=x(x+1)(x+r^2).
```

In particular, fixing just the ratio of one pair bounds the entire dimension, independently of all sizes and remaining directions. Every presentation of dimension at least three has two unequal directions, since three occurrences of the same direction give a four-term progression. An unbounded sequence of dimensions would force unbounded rational ranks in this one-parameter family. The rank inequality is unconditional. Obtaining an absolute bound on the right for a suitable pair in every cube remains open.

## A quartic shared by the parallel faces

Choose any third direction $w$ and put $s=w/u$. Let $t$ range over the distinct vertices of the face spanned by the other $d-3$ directions. Each of $t,t+u,t+v,t+u+v$ is a square, as is each of its translates by $w$. Define

```math
f_r(X)=X(X+1)(X+r)(X+1+r).
```

The smooth completion $E$ of $Y^2=f_r(X)$ is an elliptic curve. The four branch points are distinct because $r>0$ and $r\ne1$, and its monic quartic model has rational points at infinity. The change of variables below identifies its smooth model over the rationals with $E_r$:

```math
T=\frac{r(X+1+r)}{X},\qquad U=\frac{r(1+r)Y}{X^2},
\qquad U^2=T(T+1)(T+r^2).
```

Indeed $T+1=(1+r)(X+r)/X$ and $T+r^2=r(1+r)(X+1)/X$. We recover $X=r(1+r)/(T-r)$ on a dense open set. Use the elliptic group law transported from this cubic.

For $X=t/u$, the product defining $f_r(X)$ is a product of four integer squares divided by $u^4$. Thus $X$ has a rational lift to $E$, including when $t=0$. So does $X+s$. We have obtained a rational point of $E\times E$ on the locus where the second quartic coordinate equals the first plus $s$. Distinct $t$ give distinct points.

## The locus has bounded degree and contains no elliptic translate

Over the algebraic closure, its affine equations are $Y^2=f_r(X)$ and $Z^2=f_r(X+s)$. Write $B$ for the four roots of $f_r$. The two branch sets $B$ and $B-s$ are different, since a finite nonempty subset of a characteristic-zero field is invariant under no nonzero translation. Both polynomials and their product are therefore nonsquares in the rational function field. Their square roots generate an extension of degree four with Galois group the Klein four-group. The affine coordinate ring is free over the polynomial ring in $X$ with basis $1,Y,Z,YZ$. Its injection into this function field proves irreducibility even at common branch points.

Let $C$ be the closure of that affine curve in $E\times E$. Its normalization is the degree-four cover just described. At every point of $B\cup(B-s)$ its inertia group has order two. At a common root both functions are a uniformizer times a unit, and every unit is a square in the completed local ring over the algebraic closure. Infinity is unramified since both polynomials are monic of even degree. If $n$ is the number of distinct branch values, Riemann–Hurwitz gives

```math
2g-2=-8+2n,\qquad n\ge5.
```

Thus the geometric genus is at least two. A positive-dimensional abelian coset contained in the irreducible curve $C$ would equal $C$ and have genus one. Each projection of the normalization to $E$ has degree two, by the degree-four function field computation. For the product polarization formed from degree-three line bundles on the two factors, the degree of $C$ is consequently $3\cdot2+3\cdot2=12$. Both assertions include the cases in which branch sets overlap.

## Uniform Mordell–Lang

Gao, Ge and Kühne, Theorem 1.1, bound the number of cosets covering the intersection of an irreducible subvariety and a finite-rank subgroup by a constant depending only on ambient dimension and polarized degree, raised to one plus the subgroup rank. Every such coset contained in $C$ is a point. With the subgroup $E(\mathbb Q)^2$, the number of starting values $t$ is therefore at most $`c(2,12)^{1+2\mathrm{rank}\,E_r(\mathbb Q)}`$. [Gao–Ge–Kühne, Theorem 1.1](https://arxiv.org/abs/2105.15085).

In the distinct-vertex case these starting values number $2^{d-3}$. For an arbitrary presentation they number at least $(3/2)^{d-3}$ by the chain argument in the [parallel-edge bound](README.md). Taking logarithms proves the result after enlarging the absolute constant.

The reduction uses no uniform estimate for rational points on all genus-two curves. Its remaining arithmetic input for an absolute dimension bound would be a bounded-rank pair among the ratios arising in every square cube. High-rank curves with this torsion structure are known. A finite database of ranks supplies no such uniform bound. [Dujella’s constructions and rank references](https://web.math.pmf.unizg.hr/~duje/pdf/highranktorsion.pdf).

## Earlier work on a single four-square pattern

González-Jiménez and Xarles identified this same elliptic family for primitive symmetric index sets of the form $`\{0,n_1,n_2,n_1+n_2\}`$. Their Corollary 12 characterizes the extra torsion and the progressions it gives, including the zero starting square. This supplies the earlier curve identification for a single four-square pattern. The bound above uses a second translated pattern, its irreducible curve in the product, and uniform Mordell–Lang. [González-Jiménez–Xarles, §3](https://arxiv.org/abs/1301.5122).
