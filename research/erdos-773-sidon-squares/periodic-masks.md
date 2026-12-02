# Periodic selections of roots retain many integer collisions

Fix $0<\varepsilon<1/2$. Let $q\le N^{1/2-\varepsilon}$ be any positive integer and let $R$ be any nonempty subset of the residues modulo $q$, of density $\alpha=|R|/q$. Select every root $x$ in $[N,2N]$ whose residue is in $R$. For all sufficiently large $N$ depending only on $\varepsilon$, the selected squares contain at least
```math
c_\varepsilon\alpha^4 N^2\log N
```
four-element subsets with two equal square sums. This counts only collisions on four distinct roots and allows arbitrary correlations between the prime-power parts of the mask. The [unrestricted count](window-collisions.md) gives the matching order at density one. Thus periodic thinning at these moduli cannot lower the collision count, after division by the fourth power of the density, by a growing factor. It leaves open aperiodic selection, larger moduli, and exploiting the arrangement of the collisions.

The logarithm for unrestricted squares and the connection between quadratic residues and additive energy have precedent in Hanson's Theorem 1.2. His theorem bounds the mixed energy with the complete square set. Here the conclusion counts actual nontrivial collisions whose *four* roots belong to the mask, even when the ordinary fourth moment is dominated by diagonal terms. [Hanson](https://arxiv.org/abs/1706.06958)

## A finite Fourier bound

For a multiple $M$ of $q$ let $B$ be the inverse image of $R$ modulo $M$. Write $F(a/M)$ for the mean of $\exp(2\pi i a r^2/M)$ over $r\in B$. If $T_M$ counts ordered quadruples of roots in $B$ with $x^2+y^2=z^2+w^2$ modulo $M$, orthogonality gives $T_M/M^3=\alpha^4\sum_{a\bmod M}|F(a/M)|^4$. We claim
```math
T_M/M^3\ \ge\ \alpha^4\prod_{p\mid q,\ p>2}\left(1+\frac{p-1}{(p+1)^2}\right).
```

For an odd prime $p$ let $f_p$ be one on the squares modulo $p$ including zero and $-(p+1)/(p-1)$ elsewhere. Its mean is zero and its mean square is $(p+1)/(p-1)$. With Fourier coefficients normalized by $1/p$, Parseval and Hölder give
```math
\left(\sum_{a\ne0}|\widehat f_p(a)|^{4/3}\right)^3
\le (p-1)\left(\frac{p+1}{p-1}\right)^2.
```
For squarefree odd $d$ dividing $q$, multiply these test functions over the prime coordinates of $d$. The product takes the value one at every $r^2$ and its Fourier transform is supported on primitive frequencies. Average its Fourier expansion over $r\in B$ and apply Hölder again. The sum of $|F(a/d)|^4$ over reduced numerators is at least the product of $(p-1)/(p+1)^2$ over $p\mid d$. Summation over $d$, including $d=1$, proves the claim.

## Passing to integer parameters

Use the matrix and root coordinates
```math
Z=\begin{pmatrix}gu&hu\\gv&hv\end{pmatrix}
   =\begin{pmatrix}A&B'\\C&D\end{pmatrix},
\quad (x,y,z,w)=(D+A,B'-C,D-A,B'+C).
```
In these coordinates $x^2+y^2-z^2-w^2=4\det Z$ for any four entries. Let $P_q$ be the fraction of all parameter quadruples modulo $q$ with $(u,v)$ primitive at each prime dividing $q$ and with the four indicated root residues in $R$. Then
```math
P_q\gg\alpha^4
```
with an absolute constant.

For odd squarefree $q$ there is a direct verification. At each prime a nonzero matrix with zero determinant has $p-1$ decompositions as a nonzero column times a row. The zero matrix has $p^2-1$. Coordinate change is invertible. Consequently $P_q\ge (T_q/q^3)\prod_{p\mid q}(1-1/p)$. The local product simplifies to $\prod_{p\mid q}(1-4/(p+1)^2)$ and is bounded below by a positive absolute constant.

For prime powers we give the lifting detail since determinant zero at a finite modulus alone need not give a primitive factorization there. For a prime $p$ use uniform probability on the $p$-adic integers (uniform residues at every precision). For any test function $f$ depending on finitely many digits of a matrix, one has
```math
\mathbb E_{u,v,g,h}\big[1_{(u,v)\not\equiv(0,0)\bmod p}\,f(Z)\big]
=(1-1/p)\lim_{l\to\infty}p^l
\mathbb E_{Z_0}\big[1_{p^l\mid\det Z_0}\,f(Z_0)\big],
```
where $Z_0$ on the right has four independent entries. To check this on a single residue class modulo $p^k$, suppose first that the smallest valuation of its entries is $t<k$. After factoring out $p^t$ the reduced matrix has a unit entry. The two sides vanish unless its determinant is zero modulo $p^{k-t}$. Otherwise the primitive column must point in the specified column direction modulo $p^{k-t}$, giving $\varphi(p^{k-t})p^{2t}$ choices modulo $p^k$. Its row is determined, since one column entry is a unit. Thus the left probability is $(1-1/p)p^{-3k+t}$. On the right, the unit entry in the reduced matrix determines one other entry from the determinant. Each successive digit condition has probability $1/p$. For $l\ge k+t$ the density before the prefactor is $p^l p^{-4k}p^{-(l-k-t)}=p^{-3k+t}$.

For the all-zero class the left probability is $(1-1/p^2)p^{-2k}$. The unrestricted determinant density on the right tends to $1+1/p$. Indeed the nonzero rank-one classes modulo $p$ contribute $(p-1)(p+1)^2/p^3$, and matrices with all entries divisible by $p$ contribute $p^{-2}$ times the density two precisions earlier. Restricting all entries to multiples of $p^k$ multiplies the limiting density by $p^{-2k}$. This proves the identity on all classes.

Apply the identity to the mask in root coordinates. At odd primes, the coordinate transformation preserves uniform measure and the normalized determinant density. If $q$ is even, first retain the larger parity class in $R$, losing at most a factor of sixteen in the fourth power of the density. The transformed matrices fill the index-four lattice $x\equiv z$, $y\equiv w$ modulo two; the retained mask is supported there. The factor $1/4$ for that lattice exactly cancels the factor four in the density normalization from the two lost digits of the determinant. Explicitly, $2^l$ times the uniform root probability with the equality modulo $2^l$ equals $2^{l-2}$ times the matrix probability with determinant zero modulo $2^{l-2}$ and the transformed mask. For correlated masks the finite residue indicators expand as sums of products of prime-power class indicators, so the local density identities multiply term by term. Apply the Fourier bound with $M$ tending to arbitrarily high precision at the primes of $q$. The factors $1-1/p$ give the same convergent lower product as in the squarefree case, with an additional $1/2$ at the prime two. This proves the bound for $P_q$.

## Counting four distinct roots in the interval

For a dyadic $U$ take integral parameters in the rectangles below.
```math
U\le u\le17U/16,\quad 7U/8\le v\le15U/16,\quad
3N/(2U)\le h\le13N/(8U),\quad N/(128U)\le g\le N/(64U).
```
All four roots lie between $N$ and $2N$. The two intervals with centers $vh,uh$ and radii $gu,gv$ are disjoint, since $(u-v)h>(u+v)g$. This excludes all repetitions and gives a nontrivial collision for every tuple.

Uniformly in a specified admissible residue tuple, when $Cq\log(2N)\le U\le N/(Cq)$ for a sufficiently large absolute $C$, there are $\gg N^2/q^4$ lifts in the rectangle with $\gcd(u,v)=1$. For details, the two progression lengths for $u,v$ in units of $q$ are both $L=U/(16q)$ up to endpoint errors. A prime dividing $q$ cannot divide both entries. For primes $\ell\le L$ outside $q$ the total number of bad pairs is at most
```math
\sum_{\ell\le L\text{ prime}}(L/\ell+1)^2
\le L^2\sum_{n\ge2}n^{-2}+O(L\log(2L)).
```
The leading constant is less than $2/3$. For each $u$, at most $\log(2U)/\log L$ prime divisors exceed $L$. Each excludes at most two candidates for $v$. These exclusions cost $o(L^2)$ uniformly as $N$ grows since $L\gg\log(2N)$. A positive proportion of pairs remain. Each progression for $g,h$ has $\gg N/(Uq)$ choices by the upper bound on $U$. This proves the lift count.

Multiplying by $q^4 P_q$ yields $\gg\alpha^4 N^2$ tuples per band. Coprimality recovers $u,v$ from the ratio $(x-z)/(w-y)$; then $g,h$ are determined. A four-set permits at most 24 root orderings, even across bands. The assumed modulus range supplies $\gg_\varepsilon\log N$ disjoint dyadic bands for sufficiently large $N$. This proves the assertion.
