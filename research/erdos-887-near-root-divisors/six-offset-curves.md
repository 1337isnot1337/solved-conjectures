# Six fixed offsets on algebraic curves

**Unconditional curve obstruction and conditional sharp bound.** For six fixed distinct offsets, every algebraic curve on the simultaneous-square surface contains only finitely many integral points with positive reconstructed $n$. The surface could still carry a Zariski-dense set of such points. Non-density from Bombieri–Lang for surfaces would give the sharp answer $K=5$ to Erdős #887.

The simultaneous-square presentation and the use of a symmetric differential are related to [Vojta's method for Büchi's problem](https://doi.org/10.1090/conm/270/04378). The calculation below allows arbitrary distinct offsets, using the two-point-at-infinity condition in Siegel's theorem. [Xiao's proof claim](https://arxiv.org/abs/2412.16740) treats five consecutive offsets. An arbitrary fixed set of six offsets need not contain five in arithmetic progression. [Pasten's Theorem 3.7](https://arxiv.org/abs/1003.1969) already gives conditional finiteness of nonsquare monic quadratics with square values at any eight fixed offsets, even over number fields. Combined with the offset reduction, it gives $K\le7$ under Bombieri–Lang. Here the integrality of the roots and Siegel's theorem allow the cutoff of six offsets.

## The curve obstruction

Let $k$ be algebraically closed of characteristic zero. Fix a set $H\subset k$ of six distinct elements. Let $X_H^\circ$ be the affine variety with coordinates $A,B,(z_h)_{h\in H}$ and equations $z_h^2=h^2+Ah+B$. Set $F_h=h^2+Ah+B$. Let $Y$ be a nonconstant irreducible affine curve in $X_H^\circ$, and let $T$ be the smooth projective curve with its function field. Call $S$ the set of poles of the coordinate functions on $T$. Since every $z_h^2=F_h$, the set $S$ is precisely the union of the poles of $A$ and $B$. It is nonempty because the map to the affine variety is nonconstant. We prove that if $T$ has genus zero and $|S|\le 2$, then $Y$ lies on $A^2=4B$.

Consider the meromorphic quadratic differential
```math
\Omega=(dB)^2-A\,dA\,dB+B(dA)^2.
```
For every $h$ it can be written as
```math
\Omega=(dF_h)^2-(A+2h)\,dA\,dF_h+F_h(dA)^2.
```

First suppose $\Omega=0$. If $dA=0$ then $dB=0$ as well, and all coordinate functions are constant. Otherwise write $u=dB/dA$, so that $u^2-Au+B=0$. Differentiation gives $(2u-A)du=0$. If $2u=A$ we obtain $B=A^2/4$. In the other case $u$ is constant and $B=uA-u^2$. Then $F_h=(h+u)(A+h-u)$. Choose three distinct $h$ unequal to $-u$. Their square roots yield a subfield of $k(T)$ which is a degree-eight multiquadratic extension of $k(A)$. The three distinct linear polynomials give independent square classes by their distinct simple zeros. The cover of the $A$-line has ramification index two at each of the three finite roots and at infinity, with no other ramification. At infinity the linear forms have the same local square class because their quotients have constant term one in the local power series. Riemann–Hurwitz gives genus one for the intermediate curve. There is no nonconstant map to it from the genus-zero curve $T$.

Now assume $\Omega\ne 0$. No $F_h$ vanishes identically, by the identity for $\Omega$. Fix a point $P\notin S$. If $F_h$ vanishes to order $m_h$ at $P$, that order is even, is at least two, and $dF_h$ vanishes to order $m_h-1$. Here the order of a differential means the order of its coefficient in a local parameter. The identity gives
```math
\mathop{\mathrm{ord}}_P\Omega
\ge m_h-1+\min\{\mathop{\mathrm{ord}}_P dA,m_h-1\}.
```
At most two $F_h$ vanish at $P$, since the monic quadratic $h^2+A(P)h+B(P)$ has at most two roots. If two vanish, use $dA=(dF_h-dF_j)/(h-j)$ and apply the last inequality to the one with larger $m_h$. The lower bound is then at least $(m_h-1)+(m_j-1)$. With only one vanishing $F_h$, the bound is at least $m_h-1$. Thus at every $P\notin S$ the order of $\Omega$ is at least half the sum of the zero orders of the six $F_h$ there.

At a point $P\in S$ let $M$ be the maximum pole order of $A$ and $B$, and let $w_P$ be half the sum of the pole orders of the six $F_h$ there, interpreting a regular function as having pole order zero. All but at most one $F_h$ have pole order $M$, by the leading coefficient of $hA+B$. Thus $M$ is even and $M\ge2$. We claim
```math
\mathop{\mathrm{ord}}_P\Omega\ge -w_P-1.
```

- If there is no exceptional $F_h$, then $w_P=3M$. In a local parameter, $B,dA-A,dB$ has pole order at most $2M$. The possible term of order $2M+1$ cancels when both have order $M$, and otherwise one factor has order at most $M-1$. Since $\Omega=(dB)^2+dA(B,dA-A,dB)$, its pole order is at most $\max(2M+2,3M+1)=3M+1$.
- If an exceptional $F_h$ has pole order $L\le M-2$, then $w_P=(5M+L)/2$. Here $L=0$ is allowed, and the gap of at least two follows since $F_h$ is a square. The expression in terms of $F_h$ bounds the pole order by $\max(2L+2,2M+L+2)=2M+L+2$. This is at most $w_P+1$.

Every $F_h$ has total zero multiplicity equal to its total pole multiplicity. Some of the zeros could occur at $S$. In fact a zero at $P\in S$ must belong to the single exceptional $F_h$, since the other five have poles. If this exceptional $F_h$ vanishes to order $m\ge2$, improve the exceptional estimate using its actual order. The three summands in the expression for $\Omega$ have orders at least $2m-2$, $m-2M-2$, and $m-2M-2$. Here $w_P=5M/2$ and $2M+2\le w_P+1$ since $M\ge2$. Thus $\mathop{\mathrm{ord}}_P\Omega\ge -w_P-1+m/2$. This accounts for at least half the missing zero order even at a pole of other coordinates.

Summing the orders over $T$, the zero and pole contributions of each $F_h$ cancel. The degree of the divisor of $\Omega$ is therefore at least $-|S|$. On a genus-zero curve any nonzero meromorphic quadratic differential has divisor of degree $-4$. This contradicts $|S|\le2$ and completes the proof. The same degree argument in fact also excludes $|S|=3$.

## Integral points and the conditional bound

For $H\subset\mathbb Z$ and an irreducible curve defined over a number field, Siegel's theorem gives finiteness of integral points unless the normalization has genus zero and at most two points at infinity. One can count integral points on the affine curve using its affine normalization: the normalization is finite over the original curve, and generators of the normalization ring are integral over the original coordinate ring after inverting finitely many primes. A rational smooth point lifts to a point with coordinates integral outside that fixed finite set of primes. The finitely many singular points do not affect finiteness. For a geometrically reducible curve one can work on its finitely many geometric components over one number field. The curve calculation confines all exceptional curves to $A^2=4B$, which reconstructs $n=0$ in the [divisor reduction](README.md). Consequently every curve contributes finitely many integral points with positive reconstructed $n$.

For a fixed $H$ the projective closure is the inverse image of a plane under the coordinate-squaring map on projective six-space. On the plane with homogeneous coordinates $[U:V:W]$, the seven coordinate forms are $U$ and $h^2 U+hV+W$ for $h\in H$. The affine chart of the inverse image where the square root of $U$ equals one is $X_H^\circ$. The forms are pairwise nonproportional, and any three are independent by the Vandermonde determinant or by the distinctness of two offsets when one form is $U$.

The squaring map is finite and flat, as can be checked on each coordinate chart where one coordinate is set to one and the others are freely adjoined square roots. On the plane its pullback is smooth. At most two coordinate forms vanish at any point, and when two vanish their equations can be used as two local parameters. Taking their square roots therefore gives a regular local chart, while roots of the nonzero forms give étale local factors. The generic cover is geometrically integral, since the six quotients $(h^2U+hV+W)/U$ have independent square classes, as witnessed by their respective simple zero lines. Flatness excludes additional components supported outside the generic fiber. This gives a smooth geometrically integral complete intersection of four quadrics in projective six-space. Adjunction gives canonical bundle $\mathcal O(8-7)=\mathcal O(1)$, so it is of general type.

Assume rational-point non-density on smooth projective surfaces of general type over the rationals, as predicted by Bombieri–Lang. The rational points on this surface lie in a finite union of curves and points. By the curve obstruction and Siegel, the integral points with positive reconstructed $n$ are then finite. For every fixed window coefficient there are only finitely many eligible six-offset sets, so six-divisor violations occur only for finitely many $n$. The [known Pell construction](https://www.erdosproblems.com/forum/thread/887#post-7374) reaches five infinitely often. Hence under Bombieri–Lang the optimal absolute bound is five.

Without that hypothesis, any infinite six-divisor family for a fixed coefficient would give a Zariski-dense set of integral points on one of these fixed surfaces. This leaves an arithmetic non-density problem in the region $-A\le B\le0$.
