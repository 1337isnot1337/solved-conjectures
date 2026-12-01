# Witness primes in the remaining upper-bound case

**Status:** Unconditional reduction for the upper-bound side of Erdős #208. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204). The exceptional count below does not exclude isolated violations of the conjecture.

Write $\alpha=6/\pi^2$, let $H\sim c\log X/\log\log X$ for a fixed $c>0$, and put $d=\alpha c$ and $T_X=\log X/\log\log X$. A certificate for a nonsquarefree run consists of one witnessing prime $p>W=H^{3/4}$ for each offset untouched by the smaller squares. All these primes are distinct. Put

```math
a=\frac5{12},\qquad b=\frac7{12},\qquad u=b-a=\frac16,
\qquad A_0=\frac{3979}{10000},\qquad s_0=a-A_0=\frac{563}{30000}.
```

Assume $d>1/4$. For any fixed $\varepsilon>0$, outside a set of at most $X^{7/12+o(1)}$ starts $n\le X$, **every** certificate whose prime product exceeds $X^a$ satisfies the following two bounds:

- The product of its primes at most $X^{1/6}$ is less than $X^{s_0}$.
- There are at least $(d-s_0-\varepsilon)T_X$ witnesses in the band

```math
X^{3979/20000}\lt p\lt X^{5/24}.
```

The second bound places almost all the witnesses for a conjecture-scale run in one narrow range around $X^{1/5}$. For example, when $d\ge1$ it puts more than 98 percent of the witnesses in that range for sufficiently small $\varepsilon$. When $d>a$, the product condition holds for every certificate, by distinctness and Stirling's formula.

## Extracting a subproduct with help from the small witnesses

The uniform small-square count gives $m=(d+o(1))T_X$ surviving offsets. Indeed the squares at most $H$ leave $(\alpha+o(1))H$ offsets, and the additional primes up to $W$ each remove at most one more. Their number is $o(H)$. Write $v_p=\log p/\log X$, and write $S$ for the sum of the $v_p$ with $v_p\le u$ in a certificate. [Uniform small-square bound](density-expansion.md#uniform-small-square-count)

Discard all starts having a witness prime above $X^a$, or admitting a certificate with a subproduct in $[X^a,X^b]$. The first set costs $X^{b+o(1)}$ by summing $X/p^2+1$ up to $\sqrt{X+H}$, with $H$ possible offsets. For the second, a squarefree product $t$ in that interval yields at most $H^{\omega(t)}(X/t^2+1)$ starts. The sum of $H^{\omega(t)}t^{-1-\eta}$ over squarefree products of primes exceeding $W$ is $X^{o(1)}$ for every fixed $\eta>0$ by the convergent Euler product. Thus this count is $X^{b+o(1)}$ by taking arbitrarily small fixed $\eta$. [Weighted CRT count](../erdos-open-problem-screening/208-finite-range-count.md)

In any remaining certificate of product exceeding $X^a$, there is some $v_p>u$. Otherwise greedily adding logarithms until first reaching $a$ gives a sum in $[a,b]$. Also $S<a$, by the same argument on the small logarithms alone. Set $A=a-S$. There is no nonempty subset of the large logarithms with sum in $[A,b]$. A sum in $[a,b]$ has already been discarded. A sum in $[A,a)$ can be brought to $[a,b]$ by adding just enough of the small logarithms, since they total $S$ and each is at most $u=b-a$.

In particular each large logarithm is less than $A$, since it is at most $a<b$. Existence of a large logarithm gives $S<a-u=1/4$. All large logarithms exceed $A/3$ because $u>a/3$. At most two of them can lie in $[A/3,b/3]$, and at most one in $[A/2,b/2]$. Apart from these at most three witnesses, every large logarithm lies in either

```math
(b/3,A/2)\qquad\text{or}\qquad(b/2,A).
```

This uses the actual sum $S$ of the small logarithms. Even a modest such sum reduces the upper end of the triple band.

## The high band costs at most $X^{7/12+o(1)}$

For any fixed positive shift $h$, consider $w,w+h$ with prime square divisors $p^2,q^2$ and $X^{b/2}<p,q\le X^a$. The count for $w\le X+H$ is $X^{b+o(1)}$. To check uniformity down to small $w$, split $w$ and the primes into dyadic boxes, with scales $x,D,E$. The cofactor scales are $U=x/D^2$, $V=x/E^2$. If $UV\ll X^{1/100}$, the two cofactors have at most $X^{1/100+o(1)}$ possibilities for the pair. For each choice there are $O(X^{1/2})$ possible first primes, and the second is determined by the equation.

Otherwise $\log(UV)\asymp\log x$ and $\log(DE)\asymp\log x$, since $x\gg X^b$. Also $DE\gg x^{1/2}$. Reuss's fixed-shift bound gives the minimum of the two square-root terms with maximum exponent in $x$

```math
g(\psi)=\tfrac12\min(\psi,2-2\psi)+\tfrac98\psi(1-\psi)
\le\frac7{12},
\qquad \psi=\frac{\log(DE)}{\log x}.
```

Here the two pieces are respectively increasing below $2/3$ and decreasing above it. The remaining terms involving $D,E,U,V$ are $O(X^a)$, since $p,q>X^{b/2}$. This proves the high-band estimate. [Reuss, Theorem 1](https://arxiv.org/pdf/1212.3150#page=2)

## Low triples in the middle band

For any fixed distinct shifts $0,h,k$, consider triples of square witnesses with primes in $(X^{b/3},X^{A_0/2}]$ at those shifts. The count is $O(X^{b-\delta})$ for some absolute $\delta>0$, with constants allowed to depend on the shifts.

Here are the parameters for the combined determinant. In the box with first-pair product scale $X^\sigma$ and third-prime scale $X^\gamma$, put $\kappa=2\sigma$, $\nu=1-2\gamma$, and use the first width

```math
\lambda=\frac{(37/18)\kappa-(43/18)\nu}{1627/162}-10^{-5}.
```

The first determinant gives a bounded-degree cofactor curve for each third-prime interval at this width. Apply the combined-modulus estimate on its quadratic factors with layer lengths $13,15$, giving $(S,Q,P,N)=(183,15,13,28)$. On cubic factors use $17,19,21$, giving $(517,61,53,57)$. The resulting point count per third-prime interval is $O(X^{\eta_d})$ with

```math
\eta_2=\frac{183\lambda+15\nu-13\kappa}{378}+10^{-5},
\qquad
\eta_3=\frac{517\lambda+61\nu-53\kappa}{1596}+10^{-5}.
```

The factors of cofactor degree at least four cost $X^{\lambda/4+o(1)}$ by the affine box estimate. The factors of degrees zero and one, and the geometrically reducible factors, obey the bounds in the same determinant proof. [Combined determinant](combined-modulus-determinant.md#the-combined-determinant) · [Factor counts](higher-degree-triple-determinant.md#counting-points-on-the-factors)

In the limiting rectangle $2b/3\le\sigma\le A_0$, $b/3\le\gamma\le A_0/2$, the inequalities $0<\eta_d<\lambda<\gamma$ hold with fixed margins. The three relevant count exponents are $\sigma+\gamma-\lambda+v$ for $v=\eta_2,\eta_3,\lambda/4$. They are affine, so each attains its maximum at a corner. The overall maximum is less than $0.58325$ (at $\sigma=A_0,\gamma=A_0/2$, with $v=\eta_2$), strictly below $7/12$. The margin absorbs the $o(1)$ from dyadic endpoints and permits a fixed power saving in the shifted triple count.

## Applying the two bounds to a run

Fix a small positive $\epsilon_0$ with $2\epsilon_0<d-1/4$ and $2\epsilon_0<\varepsilon$. A certificate having at least $\epsilon_0 T_X$ offsets of either controlled type supplies a bounded-shift pattern of that type. To see this, partition the length-$`H`$ window into blocks of sufficiently large fixed length. The number of offsets of that type is a positive proportion of $H$, so some block contains at least the two high-band witnesses or the three low-middle-band witnesses required. Summing the fixed-shift estimates over bounded shifts and over $H$ choices of the first offset costs only $X^{o(1)}$. Thus we can discard the starts with either type in this quantity at cost at most $X^{b+o(1)}$. The low-middle type here is the part of $(b/3,A/2)$ at or below $A_0/2$.

Uniformly for the certificates, the number of small logarithms is at most $(S+o(1))T_X$: the product of that many distinct primes is at least their number factorial, and Stirling's formula is uniform on counts at most $m=O(T_X)$. If $S\ge s_0$, then $A\le A_0$, so all large witnesses except the at most three exceptions are in one of the two controlled types. This would give $m\le(1/4+2\epsilon_0+o(1))T_X$, contradicting the choice of $\epsilon_0$. Thus $S<s_0$.

Now there are at most $(s_0+o(1))T_X$ small witnesses, at most $2\epsilon_0 T_X$ of the controlled types, and at most three in the discarded logarithmic bands. The rest lie in $(A_0/2,A/2)$, which is contained in $(A_0/2,a/2)$. This proves the claimed narrow-band requirement.

Consequently, to lower the unconditional upper counting exponent to $7/12$ for larger runs, it suffices to bound the starts with a dense set of offsets having distinct prime square divisors in this narrow band. Controlling this band at the $7/12$ counting scale would still leave the uniform maximum-gap question.

## Density outside the narrow witness case

For $1/4<d<5/12$ and any fixed $0<\varepsilon<d-s_0$, the number of starts whose least-witness certificate has fewer than $(d-s_0-\varepsilon)T_X$ primes in the displayed narrow band is $(1+o(1))X\Delta_H$, where $\Delta_H$ is the fixed-length natural density. Thus in the extension beyond the earlier relative-count range, the upper-bound error is confined to starts whose least witnesses populate that band.

Use the least-assignment truncation with $Y=\exp(H^{1/3})$ and product cutoff $X^a$. Since $d<a<1/2$, the retained assignments give $(1+o(1))X\Delta_H$. Each has all its primes below the narrow band, so it is counted. Assignments with product greater than $X^a$ and too few primes in the band contribute at most $X^{b+o(1)}$, which is $o(X\Delta_H)$ because $d<a$ and $\Delta_H=X^{-d+o(1)}$. Finally, consider assignments with product at most $X^a$ but some prime exceeding $Y$. Their moduli are at most $X^{2a+o(1)}$. Even without imposing the least-prime exclusions, each gives at most $(1+o(1))X$ times its CRT class weight. The sum of these weights is $o(\Delta_H)$ by the prime tail bound, since $Y$ dominates the factor $\exp(O(H^{1/4}))$ lost in comparing class weights with least-assignment densities. [Least assignments and truncation](finite-range-density.md#truncation-in-the-model)

Run [the exact diagnostic](check_upper_witness_band.py) for subset extraction, the dyadic corner inequalities, and the Reuss exponent.
