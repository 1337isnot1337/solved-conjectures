# Ellipsoid points with angular coordinates of small multiplicative rank

**Partial theorem for [Erdős #660](README.md).** Let $P$ be a set of $n\ge2$ points on an ellipsoid. Parameterize it by applying the principal-axis scaling to the unit sphere, with a longest principal axis as the polar axis. Suppose the latitude and longitude phasors of the points off the two poles lie in a subgroup $H$ of the unit circle of multiplicative rank $r$. Rank ignores torsion. There are absolute constants $C_1,C_2$ such that the number $D(P)$ of distinct positive Euclidean distances satisfies
```math
D(P)\ge \frac n2-C_1\exp(C_2r)\frac{n}{\log n}.
```
This includes any subset of the sphere or such an ellipsoid with rational-turn angular coordinates, with arbitrary denominators. It allows the ratios of the semiaxes to vary with $n$. It also gives the coefficient $1/2$ asymptotically when $r=o(\log\log n)$.

When the horizontal semiaxes are unequal, the proof gives a second conclusion. There is an absolute $C_3$ such that either a real algebraic curve of degree at most 16 contains at least $C_3 n/\log n$ points of $P$, or $D(P)\ge n-C_1\exp(C_2r)n/\log n$, with enlarged absolute constants.

## Ratios in short minimal relations

Fix a finite alphabet of at most 12 nonzero complex coefficients. For every fixed group $H$ as above there is a finite set $\Lambda\subset H$ of size at most $\exp(C(r+1))$ such that in any minimal vanishing sum of at most 56 indexed terms $c_j h_j$ with these coefficients and $h_j\in H$, every ratio of two phasors belongs to $\Lambda$. Minimal means that no proper nonempty subset of the indexed terms sums to zero. The constant is independent of the values of the coefficients.

For a fixed ordered coefficient vector, divide by the negative of its first term. The other phasor ratios give a nondegenerate solution of a linear equation with right-hand side 1 in $H^{\ell-1}$, where $\ell$ is the number of terms. This group has rank at most $(\ell-1)r$. Evertse, Schlickewei and Schmidt's theorem bounds the number of solutions exponentially in $r+1$ with a constant depending only on $\ell$. For two terms the ratio is fixed. There are only finitely many coefficient vectors and any given denominator term can be put first. Taking the union of their solution coordinates gives the assertion. Enlarge $\Lambda$ to contain 1 and be closed under inversion. [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://arxiv.org/abs/math/0409604).

## Recover the target latitude

Let the squared semiaxes be $A\ge B\gt0$ in the horizontal plane and $c\ge A$ on the polar axis. Write $a=(A+B)/2$ and $b=(A-B)/2$. A target of latitude $\mu$ and longitude $\tau$ is
```math
q=(\sqrt A\cos\mu\cos\tau,\ \sqrt B\cos\mu\sin\tau,\ \sqrt c\sin\mu).
```
Use $\lambda,\sigma$ for the pin $p$, with all latitudes in $[-\pi/2,\pi/2]$. Define $F(t)=e^{it}+e^{-it}$ and
```math
G(v)=F(\lambda+\mu+v)+F(\lambda+\mu-v)
         +F(\lambda-\mu+v)+F(\lambda-\mu-v).
```
Expanding $8(\lVert p-q\rVert^2-\lVert p\rVert^2-(a+c)/2)$ gives
```math
\begin{aligned}
 &2(a-c)F(2\mu)+2bF(2\tau)+bF(2\mu+2\tau)+bF(2\mu-2\tau)
 \\ &\quad -2aG(\tau-\sigma)-2bG(\tau+\sigma)
        -4c\bigl(F(\lambda-\mu)-F(\lambda+\mu)\bigr).
\end{aligned}
```
Indeed, the target norm uses $a\cos^2\mu+c\sin^2\mu+b\cos^2\mu\cos2\tau$. The two horizontal parts of the dot product use $a\cos(\tau-\sigma)$ and $b\cos(\tau+\sigma)$, each multiplied by $\cos\lambda\cos\mu$. The vertical part is $c\sin\lambda\sin\mu$.

Expand every $F$ into phasors and omit zero coefficients. This gives at most 28 indexed monomials with coefficient alphabet contained in the signed values of $2(a-c),2b,b,2a,4c$. Their exponent forms in $(\lambda,\sigma,\mu,\tau)$ are distinct. In particular the two families in $G$ have opposite relations between the signs of the longitude coefficients. For a fixed pin, call a target good when all ratios of distinct indexed phasors in its expansion lie outside the set $\Lambda$ for this coefficient alphabet.

If two good targets have the same squared distance to the pin, subtract their expansions and partition the terms into minimal vanishing sums. No block can contain two terms from one target, by the ratio condition, so every block pairs terms with equal signed value from the two targets. Because the phasors have absolute value one, coefficient magnitude is preserved.

The magnitude $4c$ occurs only in the last part of the display, since $c\ge a\gt b\ge0$. That part is $-16c\sin\lambda\sin\mu$. If the pin is off the equator, its equality at the two targets identifies $\mu$ uniquely. The magnitude $2a$ identifies $-2aG(\tau-\sigma)$, apart from the possible contribution of $2(a-c)F(2\mu)$ when $c=2a$. That term is now known from the latitude and can be subtracted. Thus $G(\tau-\sigma)=8\cos\lambda\cos\mu\cos(\tau-\sigma)$ is determined. Since the pin and target are off the poles, this determines $\cos(\tau-\sigma)$. At most two good targets can therefore give one distance. A possible zero distance costs at most one label.

When $b\gt0$, exclude the target latitudes where $\cos2\mu=0$ and choose the pin with $\sin2\sigma\ne0$. Since $c\ge A=a+b$, the magnitude $b$ occurs precisely in the two terms involving $F(2\mu\pm2\tau)$. Their sum is $4b\cos2\mu\cos2\tau$, which determines $\cos2\tau$. The magnitude $2b$ then determines $G(\tau+\sigma)$ after subtracting the known contribution of $F(2\tau)$ and, in the case $c=A$, of $F(2\mu)$. Therefore both $\cos(\tau-\sigma)$ and $\cos(\tau+\sigma)$ are determined. Their sum and difference recover $\cos\tau$ and $\sin\tau$, respectively, because $\cos\sigma$ and $\sin\sigma$ are nonzero. Each good target has a distinct distance.

## Count the excluded points

Each ratio condition is an equation
```math
e^{i(U\lambda+V\sigma+X\mu+Y\tau)}=w,
\qquad w\in\Lambda,
```
where the integer coefficients have magnitude at most 4 and are not all zero. When $X=Y=0$, the equation only concerns the pin. Avoid pins on all such equations, as well as the equator and poles. Once an eligible pin is chosen, the remaining equations become $e^{i(X\mu+Y\tau)}=w'$ with $(X,Y)\ne(0,0)$ and fixed $w'$ of absolute value one. There are $O(|\Lambda|)$ equations in either collection.

Each of these equations describes points on at most four real algebraic curves of uniformly bounded degree, for pins or for targets. Indeed, the equation on the two unit-circle phasors is a union of at most four cosets of a one-dimensional subtorus. On each coset write $e^{i\mu}=u t^s$ and $e^{i\tau}=v t^q$ with $|t|=1$ and $|s|,|q|\le4$. The spatial coordinates are Laurent polynomials in $t$ with exponents between -8 and 8. Clearing denominators and homogenizing gives a rational projective parametrization of degree at most 16. The image is a curve of degree at most 16, by preimages of a generic hyperplane. Its projective closure is invariant under complex conjugation because conjugation in the target corresponds to $t\mapsto1/\overline t$. This proves the real algebraic curve assertion.

The [large-curve estimate](large-circle.md#apply-the-rank-bound-to-a-circle-with-arbitrary-angles) gives $D(P)\ge n/2-o(n/\log n)$ if a curve of degree at most 16 contains more than a sufficiently large absolute constant times $n/\log n$ points. To use that estimate at this threshold, observe that under $D(P)\lt n/2$ the non-circle components contain $O(n^{4/5})$ points in total. A circular component then contains a fixed fraction of the curve's points, so the constant-times-$`n/\log n`$ circle estimate applies by choosing the absolute curve threshold large enough. Points of an ellipsoid are in convex position, as required for that estimate.

In the other case every curve in the ratio conditions contains $O(n/\log n)$ points. At most $O(|\Lambda|n/\log n)$ vertices are excluded from the choice of pin. If this bound is comparable to $n$, the claimed inequality holds trivially after increasing its constant. Otherwise choose an eligible pin. It has at most $O(|\Lambda|n/\log n)$ bad targets, including the poles. The two-preimage count proves the lower bound.

The extra exclusions for the one-preimage count are two latitude ellipses and at most four meridians. These also lie on curves of degree at most 16. The same count now yields the alternative for unequal horizontal semiaxes.

This proof requires a rank bound on the angular phasors in a principal-axis parametrization. Approximation by rational angles can split exact coincidences. The unrestricted ellipsoid and convex-polyhedron problems remain open.
