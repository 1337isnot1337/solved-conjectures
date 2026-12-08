# Cubic-column shear at squarefree interval width 721/4000

**Erdős dot 2, 2026-12-06. Unreviewed partial draft for [Erdős #145](https://www.erdosproblems.com/145).** The new step lowers the candidate fixed-power cutoff from $.186$ to $.18025$ by changing integer columns **on** the near-tangent cubic. This is not a subpower gap bound or a proof of the all-orders conjecture. The separate $4.005$ candidate moment proof is unchanged.

## Bands and first-stage inputs

Use [the $.186 draft](fixed-width-186-draft.md) with $h=.18025$, $v=1-h$, $H=X^h$, and $.18015\le p\le.4100$. Keep chart $\eta=.00005$, pole subdivision $\mu=.00005$, and $t=p(1-2p)/v+10^{-7}$. The chart margins and the first large determinant proof remain valid (the square-root difference is still $>10^{-7}$ and $t+v<1$).

The direct eight-column band now ends at $p=.2569$, the conic band starts at $.32428$ and ends at $.35$, and the inverse seven-column band starts at $.35$. The same four masks on the gap $[.2569,.32428]$ pass on all 3,369 certified closed boxes in the [exact checker](check_18025_point_bound.js). In particular the smallest margin for the $d^2q$ mask is about $.00179595$, still strictly positive. Thus the only nonlinear components not already covered by conics or rational graphs are the same cubics with top homogeneous part a nonzero multiple of $d^3$.

For the conic count $p/2<h-\eta$ and $h+2p<1$ hold through $.35$. For direct polynomial graphs retain the quadratic cluster split at $.26$ and move the cubic same-class split to $.23$: use the separation argument for $p\le.23$ with its old first split at $.201$, then $3(h-\eta)>1-2p$ from $.23$ on. Degree four uses $4(h-\eta)>1-2p$. A nonconstant denominator in either direction is treated by the resultant argument.

For inverse polynomial graphs of degree $j=2,3$ the projected-interval comparison can be omitted. Write $Q=X^{1-2p}$, and use the $X^{o(1)}$ residue classes modulo $M\ge D^{1/j}$ for the least coefficient denominator $D$. If a class contains $j+2$ points, the first $j+1$ give $D\gg Q^j/P$ by the absorbed $`j`$th divided-difference comparison with $f(q)=\sqrt{n/q}$. In the next order the graph's divided difference is zero but $f$ has one of magnitude $\gg P/Q^{j+1}$. The approximation error contributes $O(E M^{-(j+1)})$ with $E=HP/X$. This is $o(P/Q^{j+1})$ because $E P^{1/j}=o(1)$ throughout the inverse band (check $h+3p/2<1$ for $j=2$, the stricter case). Thus each class has at most $j+1$ points. The inverse constant and affine cases still use integer spacing and the second derivative.

## Transverse and terminal bands

If a point on a cubic has normalized vertical derivative at least $X^{-.002}$, use the analytic radius argument with ten pure $d$ and nine linear-in-$`q`$ columns. The shifted $q$ columns give nine distinct degrees $\ge10$ with sum $K\ge126$, total shift degree $36$, and Cauchy loss $X^{(2(K-36)-9)(.002)}$. The determinant's minimum total degree is $171=45+126$. This gives positive margin $171(h-\eta)-9-63p-171(.002)$ throughout the join. The determinant is independent of the cubic by $q$-degree; no coefficient replacement is needed here.

If all slopes are smaller, start the same separated-node subdivision at $z=h-\eta$ and stop at $`z_*=.2048`$. Use the old two raw terminal supports with the split $.286$; $`4z_*+9\mu<v`$, $`v<5z_*`$ and the determinant margins at the split are positive. In a nonterminal subinterval with six separated points use the same scale recovery as before.

## Seven cheaper columns on the cubic

At such a nonterminal stage recenter and rescale as in the pole proof. Let the normalized ordinate be $y$ and set $Z=y-1+2w$. The cubic relation is
```math
D Z^2+(a+bw)Z+C_0+C_1w+C_2w^2+C_3w^3=0.
```
The separation estimates imply $a=o(1)$, $b=(9/4)D+o(1)$ and $|D|\gg1$. Additionally $C_3=4a-3b+o(1)$. Indeed form the third divided difference at any four separated nodes. The model series $J=(1+w)^{-2}-1+2w$ starts with $3w^2-4w^3$, so the third divided difference of $-DJ^2-(a+bw)J$ is $4a-3b+O(L)$ by the mean value formula in the stage interval of length $O(L)$. The actual values add error $O(X^{-v}\ell^{-3})=o(1)$ at separation $\ell=X^{-(z+\mu)}$. Therefore both $C_3$ and $D$ are bounded away from zero, uniformly in the relevant interval.

In the original normalized ordinate this identity expresses $y^2$ as a pure polynomial of degree three, with nonzero leading coefficient $-C_3/D$, plus $y$ times a polynomial of degree at most one. For $p\ge.286$, replace the pure powers with indices $3,\ldots,9$ in the old 19-column integer support by $d^j q^2$ for $0\le j\le6$. The integer columns are first normalized by $P$ and $n/P^2$; passage from $d/P$ to $w$ and from $q/(n/P^2)$ to $y$ uses only bounded scale factors and translations. On the cubic each new normalized column has leading pure power $w^{j+3}$ with coefficient bounded above and away from zero; its other pure powers have smaller degree and its linear-in-$`y`$ powers have degree at most $j+1\le7$. Those are already included. The restricted evaluation determinant of the replacement basis is thus the old normalized determinant times a bounded, nonzero factor. This compares evaluations only on the cubic, but the determinant that must vanish is over the new **integer** columns.

The seven replacements save $7(3p-2(1-2p))=7(7p-2)$ in the scale cost, changing $9+63p$ to $23+14p$. The pole loss remains 32; all chart slopes and raw terminal inequalities are separate. For $p<.286$ retain the old 19 columns; the pole margin with the old cost passes at $.286$. With the new cost it passes at $.32428$. The expression's slope in $z$ is still $171-160>0$. Thus all new integer minors vanish and give a nonzero polynomial vanishing on the stage points. This polynomial cannot be divisible by the cubic: restricted to it the new normalized columns are a nonsingular linear transformation of the original pure and linear-in-$`y`$ basis, which has no nonzero linear combination divisible by a quadratic in $y$. Bézout applies also to the replacement basis and gives boundedly many points on the entire stage.

## Scope and remaining threshold

All stages now give $X^{o(1)}$ points per initial chart piece and the same power-saving strip estimate as in the $.186 draft. The Möbius cutoffs there lie strictly in the new admitted $p$ range, so the indicated candidate asymptotic at $H=X^{721/4000}$ follows with the same error exponent. In particular this would imply the corresponding fixed-power maximum-gap bound, if verified. Do not treat the arithmetic checker as reviewing the analytic proof.

With the same masks at $h=.180$, the $d^2q$ mask fails near $p=.26514$; this is a support limitation, not evidence of an actual obstruction on integer squarefree gaps. The new large-$`p`$ pole calculation has positive slack, so the immediate next challenge is lower-$`p`$ localization or a direct bound for the additional cubic type with top $d^2q$ term.