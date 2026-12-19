# Many degree-one places can coexist with no short relation on Salem powers

Fix an integer $`t\ge1`$. There are irreducible Salem units $`\lambda`$ of unbounded degree $`d=2(kt+r)`$ with the following simultaneous local behavior at every rational prime $`p\le Y`$. Here $`r\ge1`$, $`Y\ge2`$ can vary with $`k`$ and $`rY=O(\log k)`$.

1. The Salem field $`K=\mathbb Q(\lambda)`$ has $`2r`$ embeddings into $`\mathbb Q_p`$. All these copies of $`\lambda`$ reduce to one.
2. In $`O_K/pO_K`$ the element $`\bar\lambda`$ has exact multiplicative order $`N_p=p^k+1`$. In its **entire period**, any $`2t+1`$ distinct powers are linearly independent over $`\mathbb F_p`$. At two this improves to $`4t+1`$ powers.
3. The native residue algebra $`\mathbb F_p[\bar\lambda]`$ has dimension exactly $`2kt+1`$. At two the elementary Hamming bound for this independence property is sharp up to an additive constant depending only on $`t`$.

For instance, one can take $`r=1`$ and $`Y=\log k`$, or let both $`r`$ and $`Y`$ grow as $`\sqrt{\log k}`$. These Salem units have total logarithmic Mahler measure $`h=O(\log d)`$ and absolute logarithmic height tending to zero. A dependence on a degree-one component does not imply any short dependence on the whole residue algebra, even if many such components occur at many small primes. The examples have unbounded total measure and leave open whether a different conclusion holds when $`h\to0`$. [Short power lattices under the total-measure hypothesis](primitive-lattices-from-five-short-powers-of-a-small-mahler-unit.md).

## Consecutive zeros of the residue relations

Take $`k`$ sufficiently large in terms of $`t`$. At each $`p`$ let $`z`$ generate the norm-one subgroup of $`\mathbb F_{p^{2k}}^\times`$ over $`\mathbb F_{p^k}`$. Its order is $`N_p`$. Let $`J_p`$ consist of the first $`t`$ positive integers coprime to $`p`$ and put
```math
          H_p=\min\{b>0:p\nmid b,\ b\notin J_p\}-1.
```
In particular $`H_p\ge t`$ and $`H_2=2t`$. The $`t`$ elements $`z^a`$, $`a\in J_p`$, have mutually disjoint Frobenius orbits of size $`2k`$. To prove this, let $`p^\ell a\equiv\pm b\bmod N_p`$ for $`a,b\in J_p`$ and $`0\le\ell\lt k`$; Frobenius to the power $`k`$ already acts by inversion. When $`\ell\le k/2`$, the bound $`2t(p^{k/2}+1)\lt N_p`$ turns the congruence into equality over $`\mathbb Z`$. The positive sign, $`\ell=0`$ and $`a=b`$ are forced. When $`\ell>k/2`$, multiply by $`p^{k-\ell}`$ to obtain the same contradiction with the positive exponent $`k-\ell\le k/2`$. Thus each $`z^a+z^{-a}`$ has degree $`k`$ and their trace polynomials over $`\mathbb F_p`$ are distinct. Write $`G_p`$ for the squarefree monic product of these $`t`$ trace polynomials.

Suppose the residue of $`\lambda`$ has components $`1`$ and $`z^a`$ for all $`a\in J_p`$. A relation $`\sum_{j=1}^s c_j\bar\lambda^{e_j}=0`$ with coefficients in $`\mathbb F_p`$ gives
```math
          \sum_j c_j=0,\qquad
          \sum_j c_j x_j^b=0\quad(1\le |b|\le H_p),
          \qquad x_j=z^{e_j}.
```
The positive exponents follow by Frobenius from the equations for $`J_p`$, since the $`p`$-free part of each $`b\le H_p`$ belongs to $`J_p`$. The negative exponents follow by applying the $`p^k`$-power map. For distinct exponents modulo $`N_p`$, the $`x_j`$ are distinct. Consecutive rows indexed from $`-H_p`$ yield a nonsingular Vandermonde minor whenever $`s\le2H_p+1`$. Thus the coefficients all vanish. This is the consecutive-zero argument for a cyclic code, applied here to the reductions of a single algebraic unit. The elliptic Sidon set and its connection with binary codes also give the four-term assertion at two. [Sidon sets and binary codes](https://www.sciencedirect.com/science/article/abs/pii/S0097316524001407).

## Prescribing genuine linear local factors as well

Let $`r\ge1`$, $`Y\ge2`$, and put $`m=kt+r`$. At each rational prime $`p\le Y`$ set
```math
          u_j=1+p+p^4 j,\qquad t_j=u_j+u_j^{-1}
                   \quad (1\le j\le r).
```
These are $`p`$-adic units $`u_j`$ and integral traces $`t_j`$. Fix any monic integral lift $`\widetilde G_p`$ of $`G_p`$ and define the degree-$`m`$ monic polynomial over $`\mathbb Z_p`$
```math
              T_p(T)=\widetilde G_p(T)\prod_{j=1}^r(T-t_j).
```
Its reciprocal lift $`V_p(X)=X^mT_p(X+X^{-1})`$ has the $`2r`$ distinct roots $`u_j,u_j^{-1}`$. In fact $`v_p(u_i-u_j)=4+v_p(i-j)`$ for $`i\ne j`$, and $`v_p(u_i-u_j^{-1})=v_p((1+p)^2-1)\le3`$. The last valuation is independent of $`i,j`$ because changes in the products are divisible by $`p^4`$. All valuations are normalized by $`v_p(p)=1`$. Differences of two inverse roots have the same valuations as differences of the original roots. All chosen degree-$`2k`$ factors are units at the linear roots because each reduction is irreducible. Therefore at each linear root $`u`$
```math
             v_p(V_p'(u))
             \le4(r-1)+\frac{r-1}{p-1}+3r\lt8r .                       \tag{2}
```
The factorial term follows by multiplying $`|i-j|`$ over $`j\ne i`$. If another monic trace polynomial agrees coefficientwise with $`T_p`$ modulo $`p^{16r+1}`$, its reciprocal lift has one $`\mathbb Q_p`$ root near each of the $`2r`$ displayed roots by Hensel's lemma. More precisely the change in each root has valuation greater than its old derivative valuation. These balls are pairwise disjoint because each pairwise difference occurs in the derivative. The new lift still has each of the prescribed simple irreducible degree-$`2k`$ factors in its reduction.

Choose an auxiliary prime $`q`$ in $`(Y,2Y+2]`$. Also prescribe the trace polynomial coefficientwise modulo $`q^2`$ to agree with $`T^m+q`$. The Chinese remainder theorem combines all requirements modulo
```math
                   D=q^2\prod_{p\le Y}p^{16r+1}.
```
In particular $`\log D=O(rY+\log(2Y))`$ by the elementary Chebyshev bound for the sum of $`\log p`$. Choose a monic solution $`Q_0`$ in the integral triangular basis $`1,C_1,\ldots,C_m`$, where $`C_j(X+X^{-1})=X^j+X^{-j}`$ for $`j\ge1`$. Use centered representatives modulo $`D`$ for all coefficients below the leading one. This gives $`|Q_0(t)|\le mD+2`$ on $`[-2,2]`$.

## The Salem lift and the scope of the obstruction

For $`B=2m+4`$ take $`Q=Q_0-BD C_{m-1}`$. At the $`m`$ points $`2\cos(j\pi/(m-1))`$, $`0\le j\le m-1`$, the signs of $`Q`$ alternate, beginning with a negative sign at $`2`$. Hence there are $`m-1`$ distinct trace roots in $`(-2,2)`$ and one above $`2`$. The auxiliary congruence makes $`Q`$ Eisenstein at $`q`$. For a root $`t`$ its field is totally real, and the element $`t^2-4`$ is negative at each compact trace root. It cannot be a square there. Thus
```math
                     P(X)=X^m Q(X+X^{-1})
```
is irreducible of degree $`d=2m`$, and the unique root $`\lambda>1`$ above the exterior trace is Salem. The coefficient at $`T^{m-1}`$ of $`C_m`$ vanishes, and $`C_{m-1}`$ is monic. The sum of the roots of $`Q`$ is therefore in $`[BD-D/2,BD+D/2]`$. Each compact trace has modulus at most two. It follows that the exterior trace $`\lambda+\lambda^{-1}`$ lies between $`BD-D/2-2(m-1)`$ and $`BD+D/2+2(m-1)`$. In particular $`\log M(\lambda)=\log\lambda=O(\log m+rY)`$ and grows at least as fast as $`\log m-O(1)`$.

The $`2r`$ Hensel roots give $`2r`$ embeddings of $`K`$ into $`\mathbb Q_p`$. The $`t`$ distinct simple irreducible degree-$`2k`$ factors in the reduction lift to unramified extensions of degree $`2k`$ each. Together these account for all $`d`$ local degrees. Thus
```math
         O_K/pO_K\simeq\mathbb F_p^{\,2r}
                               \times(\mathbb F_{p^{2k}})^{t}.
```
The image of $`\lambda`$ is one on every linear factor and a conjugate of $`z^a`$ in the corresponding large factor. All components have order dividing $`N_p`$ and the one for $`a=1`$ has exact order $`N_p`$. The minimal polynomial of this tuple is the product of $`X-1`$ and the $`t`$ distinct degree-$`2k`$ polynomials. This gives the native dimension and the consecutive-zero bound in the full maximal order.

At two, all coefficient vectors of weight at most $`2t`$ on the $`N_2`$ powers have different sums, so any residue algebra realizing the same independence must have dimension at least
```math
          \log_2\sum_{j=0}^{2t}\binom{N_2}{j}
                     =2tk-\log_2((2t)!)+o_t(1).
```
The actual dimension is $`2tk+1`$. For $`t=1`$, the large-field component has a direct description: distinct norm-one elements $`a,b`$ with $`a+b=w\ne0`$ satisfy $`ab=w/w^{2^k}`$. The sum determines their unordered pair. The degree-one component then excludes every odd-weight relation. The construction realizes these finite-field obstructions in genuine totally real trace fields with one expanding inverse pair. [Exact local and archimedean checks](verify_salem_power_relation_obstruction.gp).
