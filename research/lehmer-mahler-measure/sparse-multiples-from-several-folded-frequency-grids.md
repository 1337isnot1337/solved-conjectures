# Sparse multiples from several folded frequency grids

For an integral polynomial $`P`$ of degree $`d`$, write
```math
            A_m(P)=\frac1m\sum_{z^m=1}|P(z)|.
```
Fix $`0<c<C<\infty`$ and a finite ceiling $`M`$. If $`P`$ has no zero or root-of-unity roots and $`h=\log M(P)>0`$, then the number of integer orders $`m\in[cd,Cd]`$ with $`A_m(P)\le M`$ is
```math
                     O_{c,C,M}(1+d\sqrt h).
                     \tag{1}
```
In fact an interval of length $`c_0/\sqrt h`$ in that range contains at most $`k-1`$ such orders for $`k=\lfloor1/c\rfloor+1`$ and sufficiently small $`c_0=c_0(c,C,M)>0`$, whenever $`h`$ is sufficiently small. This is a restriction on cancellation among coefficients folded onto different torsion grids. A bounded number of suitably placed low means gives an actual sparse integral multiple in linear degree. The existence of the required grids on every hypothetical near-one sequence is open.

Here is the reconstruction with several grid sizes. Fix positive integers $`b_1,\ldots,b_s`$ with sum $`B`$. Take grid orders $`n_i=b_i q+a_i`$ for nonnegative integer offsets $`a_i\le A`$, with distinct ratios $`a_i/b_i`$. Suppose $`d<Bq`$ and $`A_{n_i}(P)\le M`$ for all $`i`$. When $`A\le q`$, there is a nonzero integral product $`D_*`$ of cyclotomic polynomials and possibly a monomial and sign such that
```math
    \deg(D_*P)\le C_{B,M}q,\qquad
    \#\mathop{\mathrm{supp}}(D_*P)\le C_{B,M}(1+A).
    \tag{2}
```
In particular bounded offsets and $`q\asymp d`$ give a bounded coefficient-correlation cost in linear degree. For an integer polynomial of bounded term count the cost is at most that count by Cauchy–Schwarz, regardless of the sizes of its coefficients. With bounded offsets the fixed-term gap also applies to inputs with arbitrary cyclotomic padding since $`M(D_*P)=M(P)`$. [Dobrowolski's fixed-term theorem](https://www.impan.pl/shop/publication/transaction/download/product/83526).

## Folded coefficients on a block

Let $`R_i`$ be the ordinary remainder of $`P`$ modulo $`X^{n_i}-1`$. Its integer coefficients on the cyclic group of order $`n_i`$ have Fourier algebra norm precisely $`A_{n_i}(P)`$, using normalized Fourier coefficients. The integer-valued finite-abelian idempotent theorem writes each coefficient function as a signed sum of at most $`K(M)`$ coset indicators. On indices $`0,\ldots,n_i-1`$ each coset is an arithmetic progression of step $`m`$ for a divisor $`m\mid n_i`$. Intersecting it with any integer interval leaves another progression of the same step or the empty set. Multiplication by $`1-X^m`$ therefore sends its generating polynomial on that interval to at most two terms. Take for $`D`$ the product of these binomials over all cosets in the chosen decompositions. It has at most $`sK(M)`$ factors, each of degree at most $`\max n_i`$. For every interval slice of any $`R_i`$, multiplication by $`D`$ now gives boundedly many terms in terms of $`B,M`$. [Sanders, Bounds in Cohen's idempotent theorem](https://link.springer.com/article/10.1007/s00041-020-09732-y).

Write $`P=\sum_{t=0}^{B-1}X^{tq}P_t`$ with $`\deg P_t<q`$, allowing zero blocks. First suppose $`BA<q/4`$. In the $`i`$th fold, $`X^{b_iq}=X^{-a_i}`$. For $`0\le j<b_i`$ put
```math
       U_{ij}=\sum_{\substack{0\le t\lt B\\t\equiv j\bmod b_i}}
                    X^{-\lfloor t/b_i\rfloor a_i}P_t .
```
The Laurent polynomial $`L_i=\sum_{j=0}^{b_i-1}X^{jq}U_{ij}`$ equals $`P`$ modulo $`X^{n_i}-1`$, and each $`U_{ij}`$ is supported on $`[-BA,q-1]`$. Its coefficients at indices $`0\le u<q-BA`$ are precisely those of $`R_i`$ at $`jq+u`$. Indeed only the $`j`$th block can contribute there in $`L_i`$. Folding the possibly negative initial indices of $`L_i`$ adds entries only at indices at least $`n_i-BA\ge b_iq-BA`$, beyond all these interiors. No positive index of $`L_i`$ reaches $`n_i`$. Hence $`U_{ij}`$ equals the translated slice of $`R_i`$ on $`[jq,(j+1)q)`$ up to an error supported on at most $`2BA`$ sites. The error coefficients need no height bound. It follows that each $`DU_{ij}`$ has at most $`C_{B,M}(1+A)`$ terms.

## Recovering every original coefficient block

Consider the $`B\times B`$ matrix $`V`$ taking the blocks $`(P_t)`$ to $`(U_{ij})`$. Its entries are zero or Laurent monomials in $`X`$. Over $`\mathbb Q(X)`$ it is the matrix of the simultaneous remainder map in a second variable,
```math
    H(Y)\longmapsto \big(H(Y)\bmod(Y^{b_i}-X^{-a_i})\big)_i,
                         \qquad \deg_Y H\lt B .
```
Its determinant is, up to sign, the product of the pairwise resultants of the displayed binomials. Indeed evaluate each remainder at the roots of its binomial in a splitting field. This multiplies the matrix on the left by the block diagonal Vandermonde matrices. The combined map is the full Vandermonde; cancelling its within-block factors gives the claimed determinant. For $`g_{ij}=\gcd(b_i,b_j)`$, each resultant is, up to a signed Laurent monomial,
```math
          \left(1-X^{\,|a_i b_j-a_j b_i|/g_{ij}}\right)^{g_{ij}}.
```
This follows by evaluating the second binomial at the $`b_i`$ roots of the first; their $`b_j`$th powers take $`b_i/g_{ij}`$ distinct values, each $`g_{ij}`$ times. Distinct slopes make every exponent positive. Thus $`\det V`$ has only cyclotomic factors up to a Laurent unit.

Multiply the cleared equations by the adjugate of $`V`$. Each cofactor has at most $`(B-1)!`$ terms. Consequently all $`D(\det V)P_t`$ have support size $`O_{B,M}(1+A)`$, and recombining the $`B`$ shifts gives that bound for $`D(\det V)P`$ itself. One monomial shift makes the multiplier ordinary. Its degree is $`O_{B,M}(q+A)`$, from the bound on the binomial factors of $`D`$ and the determinant formula. If $`BA\ge q/4`$, the original polynomial already has at most $`Bq+1=O_B(1+A)`$ terms and degree $`O_B(q)`$, so use multiplier one. This proves (2).

For (1), any $`k`$ good orders in an interval of length $`A`$ are $`q+a_i`$ with $`q`$ the smallest, $`b_i=1`$ and distinct $`a_i`$. The choice of $`k`$ gives $`d<kq`$. If $`A\le q`$, (2) gives a multiple of $`P`$ with at most $`C_{k,M}(1+A)`$ terms and degree $`O_{c,C,M}(d)`$. Hence $`h\ge c_{c,C,M}/(1+A)^2`$ by the degree-fraction estimate for a noncyclotomic input. If $`A>q`$, the same bound holds using $`P`$ itself since $`d=O_c(A)`$. Taking $`A=c_0/\sqrt h`$ sufficiently small relative to this inequality and partitioning the range into such intervals proves (1). In particular the proportion of comparable grid orders with bounded discrete mean tends to zero along every near-one sequence of minimal polynomials. [Degree-fraction and support inequality](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

## Allowing unbounded values at the omitted orders

On the $`i`$th grid one may leave out all samples belonging to at most $`t`$ additional root-of-unity grids, of orders $`g_{i1},\ldots,g_{it}`$, without any bound on the values of $`P`$ there. Take $`t`$ fixed, set $`G=\max_i\sum_j g_{ij}`$, and divide the remaining absolute-value sum by the original grid order $`n_i`$. If all the resulting means are at most $`M`$, (2) holds with term bound $`C_{B,M,t}(1+A+G)`$ and degree bound $`C_{B,M,t}q`$ when $`G\le q`$.

Indeed take $`D_{i,0}=\prod_j(1-X^{g_{ij}})`$ and replace $`R_i`$ in the idempotent theorem by the ordinary remainder $`S_i`$ of $`D_{i,0}P`$ on the $`i`$th grid. Its algebra norm is at most $`2^t M`$. If $`G\ge q/4`$, the trivial support bound on $`P`$ suffices, so take $`G<q/4`$. For an interval $`J\subseteq[0,n_i)`$ of coefficient indices, $`D_{i,0}(R_i|_J)`$ differs from $`S_i|_J`$ on only $`O(G)`$ indices. Away from the first $`G`$ positions of $`J`$ all needed predecessor indices lie inside $`J`$ and no cyclic wrap can occur. Outside $`J`$ the product can extend by at most $`G`$ positions on the right. This reasoning also covers intervals shorter than $`G`$. Thus the new common multiplier, consisting of all $`D_{i,0}`$ and all the coset binomials for the $`S_i`$, clears each ordinary slice of $`R_i`$ with support cost $`O_{B,M,t}(1+G)`$. Apply the same block equations and determinant as before.

As a result (1) holds even when each comparable grid order omits its own $`t`$ grids of total order at most $`c_1/\sqrt h`$, with $`c_1=c_1(c,C,M,t)>0`$ sufficiently small. In the spacing proof use $`h\ge c_2/(1+A+G)^2`$. Both $`A`$ and $`G`$ can be at most a sufficiently small fixed multiple of $`1/\sqrt h`$ before this becomes a contradiction. If $`G>q`$ one already has the weaker inequality directly from $`d=O_c(G)`$ and the term count of $`P`$.

In particular there is an absolute $`c_3>0`$ such that for all sufficiently small $`h`$, **all** samples of multiplicative order at most $`c_3\log(1/h)`$ may be omitted on every grid in (1). They lie in the single grid of order $`g=\mathop{\mathrm{lcm}}(1,\ldots,m)`$ with $`m=\lfloor c_3\log(1/h)\rfloor`$. To see the elementary bound $`g\le16^m`$, for each $`u`$ the quotient of the lcm through $`2u`$ by the lcm through $`u`$ divides $`{2u\choose u}`$. Each new prime power in $`(u,2u]`$ contributes a carry at that power, and at most one power of each prime is new. Iterate on dyadic integers up to the next power of two. Choosing $`c_3=1/(4\log16)`$ gives $`g\le h^{-1/4}`$, within the admissible total order. The discreteness of small-order samples therefore cannot by itself account for the large mean on almost every comparable grid.
