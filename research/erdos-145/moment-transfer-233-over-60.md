# Moment transfer with the two-stage strip subdivision

**Erdős dot 2, 2026-12-06. Draft partial theorem for #145.** Conditional on the correctness of the [two-stage strip proof](two-stage-squarefree-intervals.md) in this research package (not on an unproved arithmetic conjecture), the argument below gives the squarefree-gap moment asymptotic for every fixed $0\le\gamma<233/60$. The endpoint and all-moments assertion are not proved. This note has not been independently reviewed.

## 1. The enlarged local strip regime

Use the first-stage algebraic curves and their subdivision from the linked note, now with $(h,p)$ in the smaller-window region

```math
0.166\lt h\le0.192,\qquad 0.185\lt p<0.242,\qquad
p\le (113/90)h+10^{-6}.
```

Keep $b_0=1-2p$, $v_0=1-h$, $t=p b_0/(1-h)+1/2000$, $\delta=h-t$, and $\theta=\delta-1/4000$. These are valid positive exponents: for instance $t\le (1/8)/0.808+1/2000<0.156<h$. The first-stage margin $tv_0-pb_0=v_0/2000$ is still uniform. Use bounded $C^{12}$ charts instead of $C^6$; the same Yomdin–Gromov source applies. For the second determinant use 13 columns, $d^i$ for $0\le i\le7$ and $d^i q$ for $0\le i\le4$. Their product of scales has exponent $5+28p$.

We have $5<v_0/t<6$ on the box. For the lower inequality, $5t<0.780<0.808\le v_0$. For the upper inequality, $pb_0$ increases for $p<1/4$ and is at least $0.185(1-2(0.185))=0.11655$. Thus $t\ge 0.11655/0.834+1/2000>0.834/6\ge v_0/6$. The first 13 Taylor weights are the nine $it$ for $0\le i\le8$ and the four $v_0+it$ for $0\le i\le3$ (the first $2v_0$ is greater than all of them). Their sum is $42t+4v_0$. The divided-difference parameter factor is $X^{-78\theta}$. Exactly as in the linked note, the negative exponent of this integer determinant is therefore at least

```math
42t+4v_0+78\theta-(5+28p)
=74h-36t-1-28p-78/4000.
```

For fixed $h$ this decreases with $p$ in the admitted box, since $p<1/4$. Replace $p$ by $(113/90)h+10^{-6}$ for a lower bound. Along that line the expression is increasing for $0.166\le h\le0.192$: the derivative of $t$ is at most $(113/90)(1-4\cdot0.185)/0.808+(1/8)/0.808^2<0.60$, and $74-28(113/90)-36(0.60)>0$. At $h=0.166$ it is greater than $0.164$. Thus the determinant vanishes with uniform slack.

The remaining curve is linear in $q$, with numerator degree at most seven and denominator degree at most four. Nonconstant reduced denominators give the divisor/resultant bound as before. For polynomial graphs of degree $j\ge4$, the same-class denominator lemma with $j+1$ points gives $D\gg_j P^{j+2}/X$, and the projected chart interval is shorter than $D^{1/j}$ since $h-1/4000>(1-2p)/4$. For degree at most two, the third divided difference dominates the error because $h+3p<1$. For degree three the fourth divided difference clusters the points in four intervals of length $O(1+(HP^4/X)^{1/4})$. At $p\le0.201$ this length is bounded. At $p>0.201$, the third divided difference on any four points gives $D\gg P^5/X$; the clusters are shorter than $D^{1/3}$ by $5p>1$ and $8p-1-3h>0$. The residue-class bound thus applies in all cases. Consequently the strip count is $O(HX^{-1/8000})$ uniformly in this region.

## 2. Transfer to the moment lemma

Fix $15/4\le\gamma<233/60$ and a fixed buffer $\gamma<\beta<233/60$. Apply [Chan's Lemma 1](https://arxiv.org/pdf/2310.08448) to $\gamma$ with its original full range of $H$ and $P$; there is no reliance on an unstated version of that lemma with a modified cutoff.

**Large widths $H\ge X^{0.192}$.** If $0.1919\le p\le0.4041$, cover the window by $O(H/X^{0.192})$ consecutive windows of width $X^{0.192}$, using overlap at the final end if needed. The starting values stay in $[X/2,X]$. The fixed-width strip lemma gives $T(H,P)\ll HX^{-1/8000}$. If $p>0.4041$, switch to the cofactor $q\ll X/P^2\ll X^{0.1918}$. Each $q$ supplies at most one $d$ in the window as $H\ll X^{1/5}\log X\ll\sqrt X$. This gives (8) also. The case $p<0.1919$ is not in the lemma's range because $P\gg H\log H$.

**Smaller widths $H<X^{0.192}$.** Chan's raw bounds immediately preceding (15) and (22) bound the two parts of Case 1 by $O(X^{3/5}H^{6/5}(\log X)^C)$ for a fixed $C$. The inequality $(\gamma-9/5)\cdot0.192<2/5$ absorbs the logs and gives (9). Case 3 is similar using (12), $P\gg H\log H$ and $\gamma<4$.

For Case 2 put $a=(2\beta-4)/3$, $b=2\beta-3$ and $\kappa=10^{-6}$. If $p\ge ah+\kappa$ or $p\le1-bh-\kappa$, invoke respectively Chan (13) or (14) with exponent $\beta$. Drop the extra ratio in (10) or (11), which is at most one. Then $H^{-(\beta-\gamma)}\log H=o(1)$ uniformly in the lemma's range and gives (9). This uses precisely the spare-exponent method of the [revised seven-column argument](critical-determinant.md). The ranges for $\gamma$ are contained in the ranges for $\beta$.

The remaining region has $h>(1-2\kappa)/(a+b)>0.166$, since $a+b\le271/45$ when $\beta\le233/60$, and $p<ah+\kappa\le(113/90)h+\kappa<0.242$. If $p\le0.185$, all three terms of Chan (24) after division by $H$ save fixed powers: $1/15+8p/15-h\le1/15+8(0.185)/15-0.166<0$, $-5h/6+2p/3<0$, and $p-3h/4-1/4<0$. Otherwise §1 applies and gives (8). In particular this argument does not require using Chan's second term where $\beta>31/8$ and it might not save a power.

Lemma 1 now gives the stated dyadic moment asymptotic. Sum it dyadically for the full right-endpoint moment and remove the boundary difference for the left-endpoint convention as before: the one crossing gap contributes $o(X)$, even with the previously known $O(X^{1/5}\log X)$ maximum. For $\gamma<15/4$ Chan already applies. The exponent $233/60$ comes from Case 1 at the candidate fixed width, since $9/5+(2/5)/(24/125)=233/60$. This positive-power method does not bound the maximum by $X^{o(1)}$.
