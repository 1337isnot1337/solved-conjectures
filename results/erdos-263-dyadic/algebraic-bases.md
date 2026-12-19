# Extending the approximation theorem to algebraic bases

[Erdős 263(i)](https://www.erdosproblems.com/263) · [The argument for base 2](algebraic-approximation.md) · [Relations between indices](relations.md)

**Theorem.** Let $A>1$ be any real algebraic number. Put $E_n=A^{2^n}$ and let $b_n$ be positive integers with $w_n=b_n/E_n\to1$. The sum $\sum_n 1/b_n$ is irrational if any of the three conditions of the [index-scale theorem](relations.md) holds. In particular the conclusions for arbitrary real powers, polynomials in the logarithm and reciprocal logarithms all hold at every such base.

The underlying approximation criterion is as follows. Suppose for some $\epsilon>0$ and $n\le\rho_n\le 2^n$ with successive ratios bounded above and away from zero, there exist algebraic $z_n$ of uniformly bounded degree satisfying

```math
 h(z_n)=o(\rho_n),\qquad |w_n-z_n|\le e^{-\epsilon\rho_n}
```

for all sufficiently large $n$. Then the sum is irrational. For $\rho_n=n$ this is the same criterion as for base 2. For $\rho_n=2^n$ one can use height $o(2^n)$, provided the error is at most a fixed negative power of $E_n$.

[Koizumi, Theorem 2 and Remark 4](https://math.colgate.edu/~integers/aa28/aa28.pdf) shows countability of the possible exceptional bases and explains the implication of the broader rigidity conjecture for algebraic bases. We impose a condition on the perturbation and use no such conjecture.

## Two consecutive traces

Assume rationality. The [integer tail identities](spacing.md#integer-coordinates) through $\log C_n=o(n)$ only need $E_{n+1}=E_n^2$ and $w_n\to1$. In particular $h(r_n)=o(n)$. The beginning of the [approximation argument](algebraic-approximation.md) through its equation (2) applies here with the following details.

* The error $E_n^{-1}$ in the normalized update is at most $\exp(-(\log A)\rho_n)$. The height argument therefore gives positive $z_n$ and $z_{n+1}=z_n^2/r_n$ eventually. All belong to one number field. For fixed $n$, the height of $\sigma z_{n+j}/z_{n+j}$ is $o(2^{n+j})$, still sufficient after division by $2^j$. Thus every $\sigma z_n/z_n$ is a root of unity. Indeed its powers have bounded degree and height zero, so two powers agree.
* Put $L_n=z_n A^{2^n}$ and $Y_n=b_n-r_n/2$. The backwards logarithm calculation gives $Y_n=L_n+O(E_n^{-1})$. The two exact recurrences are

```math
 L_{n+1}=L_n^2/r_n,\qquad
 Y_{n+1}=Y_n^2/r_n+r_{n+1}/2-r_n/4. \tag{1}
```

For a positive integer $M=2^n$, let $B_n$ be the denominator of the rational $Y_n$ in lowest terms. Then $\log B_n=o(n)$, so $q_n=B_n z_n$ lies in a fixed number field and $h(q_n)=o(M)$. For any fixed $A^{-1}<\theta<1$,

```math
 |q_n A^M-B_nY_n|\ll B_n A^{-M}<\theta^M
```

eventually. Apply [Kulkarni, Mavraki and Nguyen, Theorem 1.4](https://arxiv.org/pdf/1511.08525#page=3) to the single base $A$. This one-element tuple is nondegenerate. The required sublinear height function may be taken equal to $1+h(q_n)$ at $M=2^n$ and one elsewhere.

For all sufficiently large $n$, the sum of the distinct conjugates of $B_n L_n$ is an integer by property (i) and Definition 1.3 of that paper. Any conjugate different from $B_n L_n$ comes from an embedding $\sigma$ with $\sigma(A)/A$ not a root of unity by (iii), hence with $|\sigma(A)|<1$ by (iv). Each such conjugate tends to zero exponentially in $M$ since $|\sigma(q_n)|\le\exp(o(M))$. The sum is therefore within $o(1)$ of the integer $B_n Y_n$. It equals that integer. Dividing out $B_n$ gives the exact identity

```math
 Y_n=\sum_{i=1}^d \sigma_i L_n . \tag{2}
```

Here a single list of embeddings suffices throughout a tail. Indeed the fields $\mathbb Q(L_n)$ decrease by (1) and hence stabilize. Extend the distinct embeddings of this eventual field to automorphisms of a fixed normal number field containing $A$ and all late $z_n$.

Compare (2) at $n$ and $n+1$ using (1). Since the same embeddings occur, the diagonal terms in the square cancel exactly. With $A_i=\sigma_i(A)$ and $\zeta_{i,n}=\sigma_i(z_n)/z_n$ the result is

```math
 \frac{r_n^2-2r_n r_{n+1}}{8z_n^2}
 =\frac{Y_n^2-r_nY_{n+1}}{2z_n^2}
 =\sum_{i\lt j}\zeta_{i,n}\zeta_{j,n}(A_iA_j)^M . \tag{3}
```

The left side has height $o(M)$ and tends to $-1/8$. This particular nonintegral limit is essential.

## Separating products of conjugates

There are finitely many roots of unity in the normal field. Pass to a subsequence with all $\zeta_{i,n}$ fixed. Group the products $A_iA_j$ by whether their quotient is a root of unity, using 1 as representative of the root-of-unity class. Pass to a further infinite subsequence on which the $M$-th powers of all the root-of-unity quotients within the groups are fixed. The right side of (3) now has the form

```math
 c_0+\sum_{j=1}^t c_j \lambda_j^M
```

with fixed coefficients that are sums of roots of unity. Drop zero groups, allowing $c_0=0$. No ratio between distinct entries of $1,\lambda_1,\ldots,\lambda_t$ is a root of unity. Since $c_0$ is an algebraic integer, it cannot equal $-1/8$.

If $t=0$ this already contradicts (3). Otherwise move the left side of (3) into the constant coefficient. The resulting coefficient is eventually nonzero by the limit just computed and has height $o(M)$. We have obtained infinitely many vanishing power sums in a fixed number field, with nondegenerate bases and nonzero coefficients of height $o(M)$. This contradicts [Kulkarni, Mavraki and Nguyen, Proposition 2.2](https://arxiv.org/pdf/1511.08525#page=5). Again extend one plus the maximum of the coefficient heights by one off the chosen subsequence to get the sublinear function. This proves the approximation criterion.

The [proof for relations](relations.md) now applies verbatim up to the last use of the approximation criterion. There use the theorem just proved with $\rho_n=n$. For the slower precision variant one has $h(r_n)=o(n^\theta)$ for the same reason as before, with $A^2$ in place of 4 in the product formula for $E_j$. The proof above also works with $\rho_n=n^\theta$ when $h(r_n)=o(n^\theta)$, since this latter bound is all that is used from $\rho_n\ge n$.
