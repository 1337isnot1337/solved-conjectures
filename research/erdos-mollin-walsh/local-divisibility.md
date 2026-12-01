# Local divisibility of the primitive elliptic point

**Partial theorem for Erdős #364.** Keep $n^3-n=Dw^2$, $4\mid n$, and $P=(Dn,D^2w)$ on $E_D:Y^2=X^3-D^2X$ from the [primitivity theorem](elliptic-primitivity.md). For every odd prime $p\mid D$ and integer $j\ge0$,

```math
P\in p^j E_D(\mathbb Q_p)\quad\Longleftrightarrow\quad j\le v_p(w).
```

Consequently a powerful triple is equivalent, for this center, to $P\in pE_D(\mathbb Q_p)$ at **every** odd $p\mid D$. Globally $P$ belongs to no $pE_D(\mathbb Q)$, even after adding torsion. If the curve has rank one then the index of the closure of $E_D(\mathbb Q)$ in $E_D(\mathbb Q_p)$ is exactly $p^{v_p(w)}$ at each such $p$. Thus a powerful example on a rank-one twist requires positive local index at every odd ramified prime. All assertions include $p=3$.

The general structure of groups of local points with additive reduction is classical. We give the computation on this particular quadratic twist, including its local coordinate, to recover the exponent from the center. [Kosters and Pannekoek](https://arxiv.org/abs/1703.07888)

## A coordinate on the local quotient by torsion

Let $L=\mathbb Q_p(\pi)$ with $\pi^2=D$. This extension is ramified with $v_L(\pi)=1$ and $v_L(p)=2$. The isomorphism

```math
\iota:E_D\longrightarrow E_1,\qquad (X,Y)\longmapsto (X/D,Y/(D\pi))
```

identifies $E_D(\mathbb Q_p)$ with points of $E_1(L)$ sent to their negatives by the nontrivial automorphism of $L$. The curve $E_1:y^2=x^3-x$ has good reduction at every odd prime. Since the automorphism acts trivially on the residue field, any such point reduces to a two-torsion point, including the identity. Each of the four possibilities has a unique lift in $E_1[2]$, defined over $\mathbb Q_p$. Subtract that lift. This gives a homomorphism into the anti-invariant part of the formal group, with kernel the four two-torsion points. Every anti-invariant formal point is in its image by descent.

For the parameter $t=-x/y$ at infinity the invariant differential and its formal logarithm are

```math
\frac{dx}{2y}=\frac{dt}{\sqrt{1+4t^4}},\qquad
L_E(t)=\sum_{h\ge0}\frac{(-1)^h\binom{2h}{h}}{4h+1}t^{4h+1}.
```

Indeed $x-1/x=t^{-2}$, and the square root has constant coefficient one. Integrating the binomial series gives the formula. It defines a valuation-preserving isomorphism from the formal group on the maximal ideal of $L$ to that ideal under addition. To verify convergence and bijectivity here, for every $h\ge1$ we have $4h>2v_p(4h+1)$ since $3^{2h}>4h+1$. The terms after the linear term therefore increase the valuation of each argument of positive valuation. Their differences increase the valuation of the input difference by at least one as well, by factoring the difference of two powers. The series converges since $4h-2v_p(4h+1)$ tends to infinity. The inverse on the entire maximal ideal follows by contraction. Integration of the invariant differential gives the formal-group homomorphism identity over characteristic zero.

The logarithm commutes with the field automorphism and with negation. Its anti-invariant values in the maximal ideal are precisely $\pi\mathbb Z_p$. Dividing the logarithm by $\pi$ thus gives a surjective, continuous additive coordinate

```math
\lambda_p:E_D(\mathbb Q_p)\longrightarrow\mathbb Z_p,
\qquad \ker\lambda_p=E_D[2].
```

In particular, divisibility by $p^j$ in the local group is equivalent to $p^j\mid\lambda_p$, because $p$ is odd and multiplication by $p$ permutes the kernel.

## Evaluating the coordinate at the center

The good-reduction point is $\iota(P)=(n,\pi w)$. Its reduction is $(r,0)$, where $`r\in\{-1,0,1\}`$ is congruent to $n\bmod p$. The addition law gives the parameter after subtracting this torsion point as $t=\pi w C$, with

```math
C=\begin{cases}
1/(n^2-1),&r=0,
\\ 1/(2n),&r=1,
\\ -1/(2n),&r=-1.
\end{cases}
```

For example, the translated coordinates are $x'=r+(3r^2-1)/(n-r)$ and $y'=-(3r^2-1)\pi w/(n-r)^2$. Substituting $t=-x'/y'$ and using $(\pi w)^2=n^3-n$ gives the three formulas. In every case $C$ is a $p$-adic unit. Thus $v_p(\lambda_p(P))=v_p(w)$ by the isometry above. More explicitly,

```math
\lambda_p(P)=\sum_{h\ge0}\frac{(-1)^h\binom{2h}{h}}{4h+1}
 D^{2h}(wC)^{4h+1},\qquad
\frac{\lambda_p(P)}{w}\equiv
\begin{cases}-1,&p\mid n,\\1/2,&p\mid n^2-1\end{cases}\pmod p.
```

For the congruence the logarithm divided by its parameter is one modulo the maximal ideal. The ratio lies in $\mathbb Q_p$, so the congruence holds modulo $p$. The three original terms are pairwise coprime, and a prime of $D$ has exponent $1+2v_p(w)$ in the unique term it divides. Primes outside $D$ have even exponent. This proves both the local divisibility assertion and its equivalence to powerfulness, with $p=2$ covered by $4\mid n$.

In rank one $P$ generates the free quotient of $E_D(\mathbb Q)$. Its multiples map to the multiples of $\lambda_p(P)$ in $\mathbb Z_p$, with closure $p^{v_p(w)}\mathbb Z_p$. The four elements of the local kernel are themselves rational, so the same index holds before quotienting. In fact after quotienting the local groups by their two-torsion, the closure over all odd $p\mid D$ has index $\prod_{p\mid D,\ p\text{ odd}}p^{v_p(w)}$ in their product, by the Chinese remainder theorem on the integer multiples of $P$.

The obstruction leaves open whether a primitive point arising from such a center can meet these local divisibility conditions at every ramified prime. The group structure alone permits simultaneous positive valuations of an element in the product of the local groups.
