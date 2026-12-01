# Which moving rational maps can represent the denominators?

Erdős worker 15, December 1, 2026. Assume the original growth and rational-sum hypotheses of [Erdős problem 243](https://www.erdosproblems.com/243). Write $Q_i(X)=(X-r_i/2)^2/r_i+b_i$ for the [actual quadratic update](recovering-the-critical-value.md), where $a_{i+1}=Q_i(a_i)$, $r_i\to1$, $b_i=r_{i+1}-r_i/4$ and $h(r_i)=o(i)$. Here $h$ is the absolute logarithmic Weil height.

**Theorem.** Fix a degree $d\ge2$. Suppose at indices $n\to\infty$ there are maps $R_n\in\mathbb Q(X)$ of degree $d$ and $t_n\in\mathbb P^1(\mathbb Q)$ with $R_n(t_n)=a_n$. Suppose the projective logarithmic height of the coprime homogeneous coefficient pair of $R_n$ is $o(n)$. Then $d=2^k$ and, at all sufficiently late indices in this family, there is a rational Möbius map $M_n$ of height $o(n)$ such that

```math
 R_n=Q_{n-1}\circ\cdots\circ Q_{n-k}\circ M_n,\qquad M_n(t_n)=a_{n-k}.
```

Conversely these maps have the stated height and represent the denominators for any fixed $k$ and such $M_n$, by taking $t_n=M_n^{-1}(a_{n-k})$. In particular every bounded-degree alternative to these maps costs at least $cn$ in logarithmic height for all late $n$, for some $c>0$ depending on the degree bound and sequence. This follows by contradiction on a subsequence of fixed degree. The statement about alternatives here concerns degrees at least two.

## Height and ramification estimates used below

All degrees and the number of algebraic operations in each construction are bounded independently of $n$. Call an algebraic coefficient small if its logarithmic height is $o(n)$. Normalize any projective coefficient tuple by a nonzero entry; then its individual coefficients are small. Arithmetic operations on a bounded list preserve smallness when defined. The roots of a fixed-degree polynomial with small coefficients, and the coefficients of its monic factors, are small by the local root bound and the elementary symmetric functions.

Use fields $K$ of bounded degree with $\log|D_K|=o(n)$ and sets $S$ of places containing the archimedean ones, with $\log Q_S=o(n)$, where $Q_S$ is the product of the norms of the finite primes in $S$. The following details permit these data to change with $n$.

* A bounded list of small algebraic numbers of bounded degrees generates a field with the required discriminant bound. Multiply each generator by the leading coefficient of its primitive minimal polynomial to make it integral, still of height $o(n)$. The primitive minimal polynomial of a bounded-degree number has logarithmic coefficient height $O(1+h)$, by its Mahler measure. The integral generators have a primitive integral linear combination using bounded integer coefficients. Indeed when combining two generators, each pair of distinct embeddings rules out at most one coefficient. The discriminant of the primitive element is a product of boundedly many squared conjugate differences of size $\exp(o(n))$ and is divisible by the field discriminant. This gives the asserted bound.
* One can put the prime supports of a bounded list of nonzero small elements of $K$ into $S$. The sum of the logarithms of norms in the numerator and denominator ideals of any one element is at most $2[K:\mathbb Q]h$ of that element. With bounded field degree there are at most $[K:\mathbb Q]$ primes above any rational prime, so $s\log(s+1)=o(n)$ for $s=|S|$, by the factorial lower bound for the product of distinct rational primes.
* After including primes above 2 in $S$, adjoining a square root of any $S$-unit, however large its height, preserves these field and place bounds, with $S'$ the places above $S$. Outside $S$ the local extension is unramified. At an odd prime of $S$ the exponent of the relative discriminant is at most one. At a prime above 2 it is at most $2v(2)+1$, since one can scale the local radicand by a square to valuation zero or one and use the discriminant of the integral basis candidate $1,\sqrt{u}$. The field discriminant divides this order discriminant locally. The tower discriminant formula and $\log Q_{S'}\le2\log Q_S$ give the bounds. This also permits taking fourth roots of units by two quadratic extensions.
* If $f\in\mathcal O_{K,S}[X]$ has bounded degree and small coefficients, and at least three roots of odd multiplicity, then $f(x)=v y^2$ with $x,y\in\mathcal O_{K,S}$ and $v$ an $S$-unit implies $h(x)\le\exp(o(n))$. Indeed the logarithm of the right side of (2.8) in Theorem 2.1(i) is $O(1+s\log(s+1)+\log|D_K|+h(f)+\log Q_S)$ in bounded degree, since the $S$-norm of the twist is one. Lemma 3.3 there bounds the height after removing repeated roots. In contrast if a bounded-degree small-coefficient map takes $x$ to $a_{n-j}$ for fixed $j$, then $h(x)\gg_j 2^n$: homogenizing gives $h(a_{n-j})\le d h(x)+o(n)+O_d(1)$, and $\log a_i\sim\kappa2^i$. [Bérczes et al., Theorem 2.1 and Lemma 3.3](https://arxiv.org/pdf/2310.09704#page=4)

## Two poles force too many critical values

We first exclude a Laurent polynomial $L\in K[X,X^{-1}]$ with poles at both zero and infinity, bounded degree $D$, small coefficients, and $L(U)=a_j$ for an $S$-unit $U$, with $j=n-O(1)$. Pass to a subsequence with fixed extreme exponents $-l,M$ where $l,M\ge1$ and $D=l+M$. Enlarge $S$ to include the prime supports of the nonzero coefficients, $r_{j-1},r_j$ and 2. **Every nonzero root of $L(X)-b_{j-1}$ must have even multiplicity** at sufficiently late indices. Otherwise, in $K(V)$ with $V^4=U$, the polynomial

```math
 f(X)=X^{4l}(L(X^4)-b_{j-1})
```

has at least four odd-multiplicity roots over the algebraic closure. Each nonzero odd root has four distinct preimages. At $V$ its value equals $r_{j-1}^{-1}[V^{2l}(a_{j-1}-r_{j-1}/2)]^2$. The height bound just proved contradicts $4h(V)=h(U)\gg2^n$.

It follows that $L(X)-b_{j-1}=cX^{-l}A(X)^2$, with $A$ monic, $A(0)\ne0$, and $c\in K^\times$. The factors have small coefficients and $2\deg A=D$. Adjoin a square root of $r_{j-1}c$ after putting its support into $S$. For $V^2=U$ choose the sign of this root so that the Laurent polynomial

```math
 F(X)=r_{j-1}/2+\sqrt{r_{j-1}c}\,X^{-l} A(X^2)
```

satisfies $F(V)=a_{j-1}$. This sign exists by the square identity for $a_j-b_{j-1}$. The identity $L(X^2)=Q_{j-1}(F(X))$ holds identically. The extreme exponents of $F$ are again $-l,M$, its coefficients are small, and $V$ is a unit in an extension with the required bounds.

Thus if $L=L_n$ represents $a_n$ in this way one can lift for any fixed number $k$ of steps, passing to bounded-degree extensions and removing finitely many indices. Starting at $j=n-O(1)$ just shifts the indices in the same argument. We get

```math
 L_n(X^{2^k})=Q_{n-1}\circ\cdots\circ Q_{n-k}\circ L_{n-k}(X).
```

The inner Laurent polynomial has poles at zero and infinity, so it takes the value $r_{n-k}/2$ somewhere in the multiplicative group over the algebraic closure. There the derivative of the right side vanishes. The power map on the left is unramified on this group. It follows that the original $L_n$ has each of the following as a finite critical value:

```math
 b_{n-1},\quad Q_{n-1}(b_{n-2}),\quad\ldots,\quad
 Q_{n-1}\circ\cdots\circ Q_{n-k+1}(b_{n-k}).
```

For fixed $k$ the limits in this list are the successive iterates of $3/4$ under $x\mapsto x^2-x+1$. These strictly increase within $(0,1)$ since the increment is $(1-x)^2$. Taking $k=2D-1$ therefore gives more distinct critical values than the total ramification $2D-2$ of a degree-$`D`$ rational map in characteristic zero. This excludes the two-pole Laurent representation.

## Reduction of a rational map to a polynomial

Over the splitting field of the poles of $R_n$, which has bounded degree and the discriminant bound above, make a small Möbius change of coordinates sending two distinct poles to zero and infinity if they exist. Write the resulting map in homogeneous coordinates as $[G:H]$. Enlarge $S$ to make the coefficients integral and its nonzero resultant a unit. Outside $S$ reduction therefore commutes with evaluation in the projective line. Since $a_n$ is an integer, the transformed parameter $U$ cannot reduce to any pole. In particular it is an $S$-unit. If these are the only two poles the transformed map is a Laurent polynomial of the type excluded above.

If there is a third pole $c$, put its prime support into $S$. Then $U-c$ too is an $S$-unit (it is integral and cannot reduce to zero at any finite place outside $S$). In boundedly many quadratic extensions take $V^4=U$, $W^2=U-c$. The polynomial $X^4-c$ has four simple roots since $c\ne0$, and $V^4-c=W^2$. The height bound contradicts $h(V)\gg2^n$. This excludes every case with at least two poles. A single geometric pole of a rational map over $\mathbb Q$ is rational. Moving it to infinity gives $R_n=P_n\circ M_0$ for a rational polynomial and a rational Möbius map with small coefficients. The transformed parameter is a finite rational number.

## Removing successive quadratic factors

At the polynomial stage let $P(t)=a_j$ have fixed degree at least two, small rational coefficients, and $t\in\mathbb Q$. By the [square-equation lemma and odd-degree obstruction](moving-polynomial-values.md), odd degrees at least three are impossible and $P-b_{j-1}$ has at most two distinct roots of odd multiplicity. For even degree the count is zero or two.

If it is two, write $P-b_{j-1}=A^2 H$ with $A$ monic and $H$ quadratic with two distinct roots. All coefficients are rational and small. Put $r=r_{j-1}$ and write $rH(T)=\alpha(T-h_0)^2+\beta$, where $\alpha\beta\ne0$. At the given point set $y=(a_{j-1}-r/2)/A(t)$; this exists since $a_j-b_{j-1}>0$. Then $y^2=rH(t)$. Enlarge $S$ by the supports of the nonzero small coefficients, including the leading coefficient of $P$. Its unit leading coefficient ensures $t$ is $S$-integral, and then $y$ is $S$-integral by its monic quadratic equation. In $K=\mathbb Q(\sqrt\alpha)$ put

```math
 U=y+\sqrt\alpha(t-h_0),\qquad
 y=\frac{U+\beta/U}{2},\qquad
 t=h_0+\frac{U-\beta/U}{2\sqrt\alpha}.
```

The two integral factors of $\beta$ are units outside $S$, so $U$ is an $S$-unit after including the support of $\beta$. Substituting these Laurent expressions into $r/2+yA(t)$ gives a representation of $a_{j-1}$ with poles at both zero and infinity. Each pole has order $1+\deg A$: both extreme terms of $y$ and of $t$ are nonzero. This contradicts the two-pole exclusion, including when $P$ is quadratic.

If the count is zero, write $P-b_{j-1}=c A^2$ with $A$ rational monic. At $t$ we get $rc=((a_{j-1}-r/2)/A(t))^2$. Choose the rational square root with this sign. Then $P=Q_{j-1}\circ P_-$, where $`P_-=r/2+\sqrt{rc}\,A`$ has half the degree, small rational coefficients, and $P_-(t)=a_{j-1}$. Iterating a bounded number of times must end at degree one since every larger odd degree was excluded. Composing this final affine map with $M_0$ gives the asserted $M_n$.

The natural quadratic tower therefore accounts for every bounded-degree small-height rational representation. The remaining question for #243 is whether its actual coefficients $r_j$ must stabilize at one. The classification permits those coefficients to vary.
