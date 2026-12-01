# Affine constructions with coordinate-dependent edge choices

**Partial result toward Erdős #713.** Consider the signed quotient of the [mixed-side quadrilateral chain](mixed-side-counterexample.md). Start with partial duplication of an affine polarity graph. Allow arbitrary deletions of adjacency rules at individual first-coordinate pairs, and allow a second common coefficient on arbitrary paired coordinate pairs. These changes still give at most the [partial duplication coefficient](affine-bilinear-templates.md),

```math
 L=\frac{1+2\lambda_*-\lambda_*^2}{2(1+\lambda_*)^{3/2}},\qquad
 \lambda_*=\sqrt{10}-3.
```

This covers dense choices of coordinate pairs that need not be products of a fixed number of dense sets.

## Model and witness for deletions

Over growing odd prime fields $\mathbb F_q$, take two disjoint sets $D,K\subseteq\mathbb F_q^\times$. A quotient vertex is $(x,y)$ with $x\in D\cup K$ and $y\in\mathbb F_q$. Vertices with first coordinate in $D$ are paired, and the rest are singletons. For each unordered coordinate pair allow or omit the rule $y+y'=xx'$, independently across coordinate pairs. For pairs in $D$ there is also the option of the rule $y+y'=cxx'$ for a fixed $`c\notin\{0,1\}`$, which may depend on $q$. Adjacency rules only connect distinct quotient vertices. Sign paired edges arbitrarily and take the [signed quotient lift](signed-quotient.md).

Write $a=|D|/q$, $b=|K|/q$. Let $g$ be the number of unordered distinct coordinate pairs in $D$ on which the second rule is present, divided by $q^2$. Let $h$ and $j$ be the number of missing unit-rule coordinate pairs within $K$ and between $D$ and $K$, respectively, with the same normalization and with the diagonal excluded. Choices on the diagonal account for $O(q^2)$ edges of the lift and will not affect the leading coefficient.

For any ordered pair $(x,z)$ counted by $g$ and any ordered distinct $k,l\in K$, a quadrilateral with first coordinates $k,l,x,z$ and coefficients $1,1,c,1$ is consistent exactly when

```math
 l(k-x)=z(k-cx),\qquad
 l=z\Psi(k/x),\qquad \Psi(t)=\frac{t-c}{t-1}.
```

All four first coordinates differ, so any choice of a starting second coordinate gives a simple quotient quadrilateral. Since it meets the singleton set, at least one of its unit rules on $(k,l),(x,l),(z,k)$ must be missing. This yields the deletion bound

```math
 b^2 g\le a^2 h+abj+O(q^{-1/2}).
```

### Counting witnesses uniformly over the coordinate choices

On the group $(\mathbb F_q^\times)^2$, join $(u,v)$ on the left to $(tu,\Psi(t)v)$ on the right for each $`t\notin\{0,1,c\}`$. The degree is $q-3$. Its nontrivial singular values are $O(\sqrt q)$ uniformly in $c$. In the multiplicative character basis, the eigenvalues of the translation operator are the sums of $\chi(t)\psi(\Psi(t))$. The [character-sum argument for the affine-bilinear model](affine-bilinear-templates.md#construction-and-cycle-test) applies with distinct zero, pole and origin. The same estimate holds with the pointwise reciprocal of $\Psi$. The count of adjacencies between any two subsets $U,V$ of the group is therefore

```math
 \frac{|U||V|}{q}
  +O\left(\frac{|U||V|}{q^2}+\sqrt{q|U||V|}\right).
```

Here the constant comes from the uniform Weil estimate and from $(q-3)/(q-1)^2=1/q+O(q^{-2})$.

For the total witness count take $U$ to be the $2gq^2$ ordered pairs $(x,z)$ using the second rule and $V=K^2$. Discard $k=l$, which contributes at most two choices per $(x,z)$ because $l=k$ gives a quadratic in $k$. There are $2gb^2q^3+O(q^{5/2})$ witnesses. For a witness missing the $(k,l)$ rule use $U=D^2$ and $V$ the $2hq^2$ ordered missing pairs. This bounds the number by $2a^2hq^3+O(q^{5/2})$.

For the missing $(x,l)$ rule, use $U$ the $jq^2$ ordered choices $(x,l)$ with that rule missing and $V=K\times D$, since $(k,z)=(tx,l/\Psi(t))$. This gives at most $abjq^3+O(q^{5/2})$. Reversing the quadrilateral gives the same estimate for missing the $(z,k)$ rule. The sum of the three upper bounds proves the deletion bound.

## Optimizing with the deletion bound

The number of vertices of the lift is $(2a+b)q^2$. Write $E=e(G)/q^3$. The graph using just the unit rule on all coordinate pairs has normalized edge count at most $E_0=a^2+2ab+b^2/2$. Adding the second rule gains two lifted edges for each quotient edge, and the deletions cost one lifted edge inside the singleton set and two between the parts. Counting across distinct coordinate pairs gives

```math
 E\le E_0+2g-h-2j+O(q^{-1}).
```

The unconditional bound $E\le 2a^2+2ab+b^2/2$ follows by counting every allowed pair and coefficient, including all diagonal pairs before loop deletion. If $a+b\le1/16$ this gives $E/(2a+b)^{3/2}\le\sqrt{1/8}/2$. Below assume $a+b\ge1/16$, which keeps this normalization bounded away from zero.

If $b\ge\sqrt2 a$, the deletion bound gives $2g\le h+2j+O(q^{-1/2})$. Indeed $2a^2\le b^2$ and $ab\le b^2$, and $b$ is bounded below. The resulting bound $E\le E_0+O(q^{-1/2})$ gives coefficient at most $L+O(q^{-1/2})$ by the [previous optimization](affine-bilinear-templates.md#optimizing-the-edge-count) for $a+b\le1$ and $r=0$.

If $11/9\le w=b/a\le\sqrt2$, then $a$ is bounded below and $ab\le 2a^2$. Thus $w^2g\le h+2j+O(q^{-1/2})$. In this interval $g\le a^2/2$ gives

```math
 E\le E_0+(2-w^2)g+O(q^{-1/2})
 \le 2a^2+2ab+O(q^{-1/2}).
```

Using $a+b\le1$, the upper coefficient is at most $2\sqrt{1+w}/(2+w)^{3/2}+O(q^{-1/2})$. It decreases with $w$, and its square at $11/9$ is $6480/24389$.

Finally, if $b/a\le11/9$, the physical fraction of singleton vertices is $s=b/(2a+b)\le11/29$. Apply the [mixed-codegree bound](mixed-codegrees.md#three-moment-bounds) in this smaller interval. With its function $F(s)$ and $k=(15-9s)/20$, the polynomial $k^2(1073/1000-F(s))$ has coefficients, in increasing order and scaled by $16{,}000{,}000$,

```text
657000, -1413400, -4625980, 13649375, -10631250,
3922425, -4957200, 4625505, -590490, -531441
```

After substitution $s=(11/29)t$, the smallest degree-nine Bernstein coefficient on $0\le t\le1$ is $15031275067206/226674155872953125>0$. Thus the square of the upper coefficient is at most $1073/4000+O(q^{-1})$. The exact comparisons

```math
 \frac{6480}{24389}<\frac{1073}{4000}<\frac{2209}{8232}\le L^2
```

use the partial duplication coefficient at $\lambda=1/6$ in the last step. These cases prove the upper limit. Choosing the unit rule everywhere and omitting the second rule attains $L$ by the [partial duplication construction](affine-bilinear-templates.md#attainment-and-remaining-gap).

The [full affine support argument](affine-full-edge-support.md) extends this result to arbitrary dense affine vertex sets and choices of individual physical edges, including split cross edges. Both bounds use the common unit rule wherever singletons are involved and a single additional coefficient on the paired part.
