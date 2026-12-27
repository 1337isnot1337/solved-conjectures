# Transport of Laurent coefficients across two adjacent mutations

This is a partial result for [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042). We use [Berenstein and Zelevinsky's quantum seeds](https://doi.org/10.1016/j.aim.2004.08.003). Write $v=q^{1/2}$. All Laurent expansions are in based monomials, and a positive coefficient belongs to $\mathbb N[v^{\pm1}]$.

## The transfer

Let $V$ be a seed with extended exchange matrix $B$ and labels $k,l$ such that $c=|b_{kl}|>0$. Put $W=V[l]$ and let $Y$ be the variable in direction $k$ of both seeds. Suppose $f\ne0$ is Laurent in $V,W,V[k],W[k]$. Let $m$ be the least exponent of $Y$ in $f$ at $V$.

**Proposition.** For each integer $a<m+c$, the entire slice of $f$ with exponent $-a$ in direction $k$ at $W[k]$ is carried to the corresponding slice at $V[k]$ by an invertible monomial substitution. In particular positivity of these two slices is equivalent.

Thus if $m\ge-c$ and $f$ is positive in $W$ and $V[k]$, it is positive in $W[k]$. Indeed the proposition covers every strictly positive exponent of the new $k$-variable, and the remaining part comes from nonnegative powers of $Y$ in $W$ by the reverse exchange formula.

### Proof

Take degree in the exponent of $Y$. As in the valuation argument for the return theorem, the leading substitution from $W$ to $V$ is the based monomial isomorphism
```math
 \phi(M_W(h))=M_V(Eh),\qquad
 E e_l=-e_l+[-s b_l]_+,\qquad E e_i=e_i\quad(i\ne l),
```
where $s$ is the sign of $b_{kl}$ and $b_l$ denotes column $l$. The $k$-th row of $E$ is the $k$-th identity row. The two exchange terms for $l$ have degrees $0$ and $c$. The map $\phi$ preserves multiplication because $\Lambda_W=E^T\Lambda_V E$.

Under the actual substitution into $V$, a monomial of $W$ of degree $d$ differs from its image under $\phi$ by terms of degree at least $d+c$. This is immediate for nonnegative powers of the exchanged variable. For its inverse, factor off the degree-zero term and expand the inverse of one plus a term of degree $c$ as a skew Laurent series. The same bound follows for every integer power. The leading substitution is injective, so the least degree at $W$ is also $m$. For $a<m+c$ the $a$-th homogeneous part of $f$ in $V$ is therefore $\phi$ of its $a$-th part in $W$.

We explain why $\phi$ also identifies the two tori after mutating $k$. For $T=V,W$ set
```math
 R_T=M_T(b_{k,T}),\qquad P_T=M_T(-e_k+[-b_{k,T}]_+),
 \qquad Z_T=(1+v^{d_k}R_T)P_T,
```
where $b_{k,T}$ is column $k$ and $d_k$ is the compatibility integer. The ordered product is the exchange partner of $Y$ by compatibility. The signed matrix mutation formula gives $E b_{k,W}=b_{k,V}$ because $[s b_{lk}]_+=0$. It follows that
```math
 \phi(Z_W)=Z_V P_V^{-1}\phi(P_W).
```
The last two factors form a single monomial up to a power of $v$, with degree zero. The other generators of $W[k]$ map bijectively on exponent lattices to the torus omitting $Y$ in $V$. Hence $\phi$ induces an invertible monomial substitution from $W[k]$ to $V[k]$ preserving the new $k$-degree. Multiplication by a power of $v$ preserves positivity in either direction.

In the skew Laurent ring over the division ring of the other variables, $Z_T$ is homogeneous of $Y$-degree $-1$. Therefore the part of $f$ of degree $a$ in $T$ equals its part of degree $-a$ in $T[k]$, as elements of the common skew field. Combining these two identifications proves the proposition.

## A pair of interlacing returns

Consider the word $i k U i k$, where $i\ne k$ and $U$ avoids both letters. Let $n$ be the absolute value of the entry in row $k$, column $i$ at the starting seed, and $c$ the absolute value at the seed $V$ reached by $i k U$. Suppose the path $U$ is positive with $i,k$ frozen.

**Corollary.** If $c=0$ or $c\ge n$, the entire path is positive. In particular the result holds for $n\le1$ regardless of the new coupling.

Indeed both paths ending at $V[i]$ and $V[k]$ are positive. For $V[i]$ use the return theorem outside the disjoint concatenation $kU$. For $V[k]$ use the disjoint prefix $i$ and the return $kUk$. In these uses any extra labels not being mutated are frozen. If $c=0$ the final two mutations commute and the full word can be read as $i(kUk)i$.

Otherwise each starting mutable variable has least $k$-exponent at least $-n$ at $V$, with one possible exception. The starting $i$-variable is a sum of two terms with $k$-exponents $0,n$ just after the first mutation. The second mutation negates these degrees, and the intervening word avoids $k$. Starting variables outside $i,k$ have least degree zero there. The exception is the starting $k$-variable, whose least degree is $-1$. Since $c\ge\max(1,n)$, the proposition applies to each variable. This proves the corollary.

## A necessary condition for a shortest failure

Choose a shortest path violating positivity, allowing any integral compatible seed. Suppose it ends in $l k$ with $c=|b_{kl}|>0$ just before these two steps. For a starting variable having a negative coefficient at the end, let $m$ be its least $k$-exponent before these two steps. Every negative coefficient then has final $k$-exponent $h$ with
```math
 1\le h\le -m-c.
```
Indeed both one-step extensions of the prefix are positive by minimality. The reverse exchange at $k$ covers $h\le0$ and the proposition covers $-h<m+c$. In particular the preexisting pole order must be strictly larger than the coupling $c$. This argument leaves open the smaller positive exponents when that inequality holds.
