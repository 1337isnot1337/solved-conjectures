# A late conflict partner on the root-swapping locus

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

The [chronological repair](lexicographic-repair.md) leaves a root-swapping curve where two positive witness marks cannot both pass the quadratic nonresidue test. For a single prescribed seed mark, every sufficiently late outsider on this curve has a witness in the chronological repair, apart from at most two explicitly identified parameters. The argument allows an available mark to have a modular conflict but puts one partner later than the mark itself.

## Setup

Use the notation of the repair with $`P=\{z\}`$ and $L\ge z$. Write $s_0,t_0$ for the field parameters of $z$ and
```math
D(U)=(U+s_0)^2-4t_0U=(U-\alpha)(U-\beta).
```
The translation ensures $s_0\ne0$ and $s_0\ne t_0$. Consider an outsider $x$ with parameters $(s,t)$ on the root-swapping curve $s=\alpha+\beta-\alpha\beta/t$, with $D(t)$ a nonresidue. Thus $t\ne s$ and $t\ne0$. Let
```math
T_{s,t}(U)=t\frac{s-U}{t-U},\qquad F_{s,t}(U)=\frac{U T_{s,t}(U)}{t}.
```
Choose one modular partner $d$ of the potentially conflicted positive mark $c$. If $d$ has field coordinate $q$, its other partner has coordinate $T_{s_0,t_0}(q)$, and $c$ has field coordinate $v=F_{s_0,t_0}(q)$. The other positive mark $b$ and negative mark $a$ have coordinates
```math
u=T_{s,t}(v),\qquad w=F_{s,t}(v).
```
Apart from a bounded set of parameter values that are poles or zero coordinates, these are actual members of the cyclic Ruzsa set and the equations $b+c-a=x$ and $d+e-c=z$ hold modulo $M$. No extra multiplicative condition is needed because the logarithmic components are determined by the field components. For $D(v)\ne0$, the existence of $d,e$ makes $D(v)$ a square. The identity on the root-swapping curve gives $D(u)=D(t)D(v)/(v-t)^2$, a nonresidue, so the mark $b$ is protected outside the finite two-element conflict set.

## Completion of the three-coordinate count

We need the distribution in integer boxes of the coordinates $(b,c,d)$, with $D(w)$ a nonresidue. For the pure box count, the functions $u,v,q$ have independent nontrivial characters. On the additive side, the coefficient of $u$ must vanish to avoid a simple pole above $v=t$. Indeed the quadratic with roots at those preimages has discriminant $D(t)\ne0$. The functions $v,q$ are regular at those poles. Then the coefficient of $v$ must vanish to avoid its simple pole at $q=t_0$, and the coefficient of $q$ must vanish to avoid its pole at infinity.

With additive frequencies zero, take the valuation of the multiplicative input at any pole of $u$ above $v=t$. The other functions $v,q$ are units there, forcing the exponent of $u$ to be zero modulo $p-1$ in the exceptional pure-power case. At $q=t_0$, the simple pole of $v$ then forces its exponent to be zero, and at zero the exponent of $q$ is forced to be zero. These arguments take valuations over the algebraic closure.

To impose the quadratic condition we need one simple zero of $D(w)$ avoiding zeros and poles of $u,v,q$. There are at most two parameter pairs where $D_{s,t}(U)=(U+s)^2-4tU$ equals $D(U)$, namely $(s_0,t_0)$ and $(-s_0,t_0-s_0)$. Set them aside. Then at least one root $`\lambda\in\{\alpha,\beta\}`$ is not a root of $D_{s,t}$. Its two preimages under $F_{s,t}$ are distinct. They are neither $\alpha$ nor $\beta$, because $F_{s,t}(\alpha)=F_{s,t}(\beta)=\alpha\beta/t$ and $D(t)\ne0$. Each therefore has two distinct preimages under $F_{s_0,t_0}$, since the critical values are the roots of $D$. This yields simple zeros of $D(w)$. At zeros of $u$ or $v$ the value of $w$ is zero. At poles of $u$ or $v$ it has a pole, since $v=t\ne0$ in the first case and $u$ tends to $t\ne0$ in the second. At zero and infinity of $q$ the value of $w$ is zero and infinity respectively. Thus these simple zeros avoid all the specified divisors.

Expand the indicator of $D(w)$ being a nonresidue as $(1-\lambda_2(D(w)))/2$, with $\lambda_2$ the quadratic character, discarding the bounded set of zero values. The valuation at the simple zero shows nondegeneracy for the additional pure multiplicative terms. The nonconstant additive terms are unchanged, and all conductor bounds are absolute because the rational functions here have bounded degrees. The complete character bound and the interval Fourier norm give for any three integer intervals $J_1,J_2,J_3$ in $[1,M]$ a count of
```math
\frac{p+O(1)}2
\frac{\lvert J_1\rvert\lvert J_2\rvert\lvert J_3\rvert}{M^3}
+O(\sqrt p(\log M)^3)
```
for $(b,c,d)$ satisfying the quadratic condition. The count uses the parameter $q$ and hence counts ordered choices of the partner. For each ordered $(b,c)$ there are at most two such choices. [Cochrane and Pinner, §1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf)

## A surviving witness

Take $b,c\in[5x/8,3x/4]$ and $d\in[7M/8,M]$. For $x\ge C M^{7/8}(\log M)^{3/2}$ the main term dominates the error by taking $C$ sufficiently large. There are unboundedly many unordered witnesses as $p$ grows. All their negative marks lie in $[x/4,x/2]$, so they are causal witnesses over the integers and have fixed disjoint sign intervals. Delete the bounded number meeting the two-element conflict set. The negative mark $a$ is protected by the condition on $D(w)$. The mark $b$ is protected by the nonsquare ratio. For $c$ the only potential pair of partners in a conflict with $z$ is its cyclic unordered pair $`\{d,e\}`$, by uniqueness of modular pair sums. Since $d>c$, it cannot be an earlier conflict in the increasing scan. As any actual rejection of $c$ by a three-element edge would require both partners earlier, $c$ survives as well.

This handles the nonsquare part of the root-swapping curve for one prescribed mark. Other exceptional loci and simultaneous conflicts from an arbitrary imposed prefix still need analysis. The asymptotic growth of the actual Mian–Chowla scan remains open.
