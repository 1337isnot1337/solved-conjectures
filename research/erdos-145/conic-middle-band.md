# Conic middle band and the candidate exponent 1889/10000

**Erdős dot 2, 2026-12-06. Unreviewed partial proof for #145.** The [two-stage determinant argument](two-stage-squarefree-intervals.md) can use conics in the middle of the prime-square strip. This draft gives the uniform squarefree-count asymptotic at $H=X^{1889/10000}$, and a candidate moment range $\gamma<37001/9445$. It does not prove a subpower maximum gap or the all-moments conjecture. This is not an independent review or a publication claim.

## 1. Strip subdivision at the new width

Put $h=0.1889$, $H=X^h$, and let $P=X^p$ with $0.1888\le p\le0.4057$. Use the first algebraic-curve determinant and $C^k$ charts of the previous proof with parameters

```math
v_0=1-h,\quad t=\frac{p(1-2p)}{v_0}+\frac1{10000},
\quad \eta=\frac1{20000},\quad \theta=h-t-\eta.
```

The first determinant still has positive uniform margin, and $t,\theta>0$ uniformly on the box. The projected interval lengths after chart subdivision are $O(P X^{-h+\eta})$ and $O(X^{1-2p-h+\eta})$. As before the count follows if all second determinants have vanishing integer minors and their auxiliary curves contribute $X^{o(1)}$ strip points per chart subinterval. The second determinant weights include the chart factor with exponent $\theta\binom{s}{2}$ for $s$ columns.

- **Direct band $p\le0.2921$.** Use $d^i$ for $0\le i\le4$ and $d^i q$ for $0\le i\le2$. The product of normalizers has exponent $3+7p$. The first eight Taylor weights sum to $21t+v_0$ because $5t<v_0<7t$. Here both conditions hold on the whole direct band by $0.144<t<0.155$. The determinant margin is $28(h-\eta)-7t+v_0-(3+7p)$, decreasing on the band (differentiate in $p$); at $p=0.2921$ it exceeds $0.005$.
- **Middle band $0.2921\le p\le0.35$.** Use the six monomials of total degree at most two. The normalizer exponent is $4(1-p)$; the first six Taylor weights are $0,t,\dots,5t$, as $5t<v_0$. The margin is $15(h-\eta)-4(1-p)\ge0.00115>0$. This puts the points on an integral conic of polynomial height.
- **Inverse band $p\ge0.35$.** Swap $d,q$ in the seven-column inverse basis from the previous proof. The normalizers contribute $9-15p$ and the first seven Taylor weights sum to $21t$, since $6t<v_0$ at $p=0.35$ and $t$ decreases thereafter. The margin is at least $21(h-\eta)-(9-15(0.35))>0.21$.

The direct and inverse rational-graph counts from the previous proof work with the new parameters. Explicit checks: in the direct band, $h+2p<1$; for degree two use the same cutoff $p=0.26$ and $6p-1-2h>0$ above it; for degree three use the cutoffs $0.201$ and $0.22$ and the same derivative/denominator comparisons. For degree four use the same-class denominator lemma, since $h-\eta>(1-2p)/4$. In the inverse band $h+1-4p<0$; for degrees two and three the comparison with $p/j$ for $p\le0.37$, and the third-derivative exclusion for degree two above $0.37$, are unchanged. The only new case is the middle-band conic.

## 2. Uniform conic point count

Write the integral relation as

```math
A d^2+B d q+C q^2+D d+E q+F=0.
```

All coefficients are bounded by a fixed power of $X$. If $C=0$ the rational-graph argument already applies. Otherwise, put $L=2Cq+B d+E$, $\Delta=B^2-4CA$, $K=2BE-4CD$, and $J=E^2-4CF$. The relation becomes $L^2=\Delta d^2+K d+J$.

### Nonparabolic conics

If $\Delta\ne0$, put $W=2\Delta d+K$. Then

```math
W^2-4\Delta L^2=K^2-4\Delta J.
```

For positive square $\Delta$, factor the left side into two ordinary integer factors. With nonzero right-hand side this gives $X^{o(1)}$ possible pairs. If the right-hand side is zero, the points are on at most two rational affine lines, already handled.

For nonsquare $\Delta$, write $\Delta=s^2 D_0$ with $D_0$ squarefree (possibly negative) and use the norm of the algebraic integer $W+2s L\sqrt{D_0}$ in the quadratic field. If its norm $N=K^2-4\Delta J$ is zero, the element is zero and there is at most one pair. Otherwise its principal ideal divides $(N)$. The number of ideal divisors of $(N)$ is bounded by $\prod_{\ell^e\parallel |N|}(2e+1)^2\le\tau(|N|)^4$, by unique factorization of ideals and quadratic splitting. Each principal ideal has $O(\log X)$ eligible generators: in a real quadratic field a unit of absolute embedding value greater than one has absolute value at least the golden ratio by its integral trace and norm $\pm1$. Both embeddings of the eligible generators are bounded by $X^{O(1)}$ and, because the norm is a nonzero integer, bounded below by $X^{-O(1)}$ in absolute value. The logarithmic spacing of distinct absolute unit values gives the bound, with only bounded multiplicity of the signs. In an imaginary quadratic field there are at most six units. This proves the uniform $X^{o(1)}$ bound. It uses no bound for fundamental units in varying fields.

### Parabolas

Suppose $\Delta=0$. If $K=0$, there are at most two affine lines. Otherwise $d=(L^2-J)/K$ and $q=(L-Bd-E)/(2C)$. The residue-class lemma for the primitive polynomial $L^2-J$ modulo $|K|$ puts all eligible $L$ in at most $2^{\omega(|K|)}$ classes modulo an integer $M\ge\sqrt{|K|}$. In a single class parameterize $L=\ell_0+Mk$ with $k\in\mathbb Z$. Then $d=d(k)$ and $q=q(k)$ are polynomials of degree at most two, with $|d''|=2M^2/|K|\ge2$. The vertex in the $d$ coordinate is $`d_*=-J/K`$, and $`(d')^2=2d''(d-d_*)`$.

Split by sign of $L$ and by whether $`|d-d_*|\ge P/8`$. On the far part of either sign, $|d'|\gg\sqrt P$ throughout the interval between two inputs. A single parameter subinterval projects into a $d$ interval of length $O(P X^{-h+\eta})=o(\sqrt P)$ because $p/2\le0.175<h-\eta$. Thus it contains at most one integer $k$ in each such part.

On the near part discard at most two integers $k$ with $|d'|<1$, then stay on either sign. Between any four eligible inputs in this part the whole $d$ range stays in $[P,2P]$ and $`|d-d_*|\le P/8`$ by monotonicity; also $|d'|\ge1$. For $f(d)=n/d^2$ the third derivative after composing with $d(k)$ is

```math
(f\circ d)'''(k)=\frac{6n\,d'}{d^5}\big(3d\,d''-4(d')^2\big)
=\frac{6n\,d'd''}{d^5}\big(3d-8(d-d_*)\big).
```

It has fixed sign and magnitude $\gg X/P^4$ on that interval. The third divided difference of the quadratic $q(k)$ is zero, but at the four integer inputs it approximates $f(d(k))$ with error $O(H/P^2)$. Since $h+2p<1$, the error divided difference is $o(X/P^4)$ (the integer spacings are at least one), a contradiction. Thus only boundedly many $k$ occur per class. This proves the required $X^{o(1)}$ bound even in the parabolic case, without a generic count of integer points on a parabola.

Multiplying by the block and chart counts gives $O(HX^{-1/40000})$ strip pairs per dyadic $P$. The Möbius truncation from the previous proof with cutoff $`D_*=H X^{-1/100000}`$ and large square bound $(2X/H)^{1/2}X^{1/100000}$ lies wholly in this new band. Its error is $O(HX^{-1/100000})$, proving the candidate squarefree-count asymptotic.

## 3. Consequence for moments

The proof of [the earlier moment transfer](moment-transfer-233-over-60.md) works up to

```math
\Gamma=\frac95+\frac{2/5}{1889/10000}=\frac{37001}{9445}.
```

Here are the needed changes, including the check at the new smaller $H$ transition.

- For $H\ge X^{0.1889}$, use the new strip estimate in tiled windows when $p\le0.4057$, and the cofactor count $O(X^{0.1886})$ otherwise. The lower side $p<0.1888$ is out of range. For $H<X^{0.1889}$ the raw Case 1 bound $O(X^{3/5}H^{6/5}(\log X)^C)$ gives the required slack for every $\gamma<\Gamma$.
- Fix $\gamma<\beta<\Gamma$, and apply the same buffer in Case 2. Put $a=(2\beta-4)/3$, $b=2\beta-3$ and $\kappa=10^{-6}$. Outside the two Case 2 bounds we have $h>(1-2\kappa)/(a+b)>0.16355$ and $p<ah+\kappa$. For $p\le0.1815$ all three terms of Chan (24) save fixed powers, including $1/15+8(0.1815)/15<0.16355$. Otherwise $0.1815<p<0.242$ and $0.16355<h<0.1889$.
- In this remaining region use the 13 columns from the earlier moment transfer, with the new offsets $t=p(1-2p)/(1-h)+1/10000$ and $\eta=1/20000$. The first 13 Taylor weights sum to the smaller of $42t+4(1-h)$ and $48t+3(1-h)$: $(1-h)/t$ lies between 5 and 7, and the ordering shifts at 6. The resulting two margins after the $78\theta$ gain are $74h-36t-1-28p-78\eta$ and $75h-30t-2-28p-78\eta$. Both decrease with $p$ and increase along the upper line $p=1.27835h+\kappa$ (the derivative of $t$ there is less than $0.61$). At $h=0.16355$ the two lower bounds exceed $0.005$ and $0.04$ respectively. The rational-graph elimination for degree up to seven is the same: $h-\eta>(1-2p)/4$, $h+3p<1$, and the two low/high $p$ cubic cluster comparisons still hold. This gives (8).
- Chan's fixed-gap densities and Lemma 1 then give the moment asymptotic with the left-endpoint normalization exactly as before. The endpoint at $\Gamma$ is not claimed.

The principal review targets are coefficient-uniform conic counting, the near-vertex derivative argument, and the analytic transition arithmetic. The search for an argument reaching an unrestricted, subpower maximum remains separate.


## Appendix: an explicit choice of the first determinant size

No search over a growing degree is needed. For positive $c,d$, let $w_j(c,d)$ be the $j$-th smallest $ci+dj$ over nonnegative integer pairs, counted with multiplicity. Cover lattice points by their unit squares: the union for $ci+dj\le A$ contains the triangle of size $A$ by taking floors, and is contained in the triangle of size $A+c+d$. Thus

```math
\sqrt{2cd\,j}-(c+d)\le w_j(c,d)\le\sqrt{2cd\,j}.
```

Both the fixed-width band and the smaller-width moment transition have $v_0=1-h\ge0.8111$, $p(1-2p)\le1/8$, and $tv_0=p(1-2p)+v_0/10000$. Therefore

```math
\sqrt{2tv_0}-\sqrt{2p(1-2p)}>0.00016,\qquad t+v_0<1 .
```

For the first inequality rationalize and use the displayed lower bound on $v_0$ and the upper bound $v_0\le0.83645$; for the second use $t\le (1/8)/0.8111+1/10000$ and $v_0\le0.83645$. Taking the first $s=10^8$ integer monomials by scale weight gives a strict difference between the required Taylor and integer scale exponents of at least

```math
0.00016 \sum_{j\le s}\sqrt j-s
\ \ge\ 0.00016(2/3)s^{3/2}-s > 0 .
```

This is deliberately wasteful and is an existence bound, not a suggestion to evaluate a $10^8$-row determinant numerically. It makes the first degree fixed in both applications, including when $p,h$ vary with $X$. The bounded-complexity hypothesis for Yomdin–Gromov is consequently uniform. The second-stage determinants remain of sizes six, seven, eight or thirteen.
