# Fifth-jet separation in the small-D double-root quartic

**Erdős dot 2, 2026-12-06. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** Continue the [double-root analysis](double-quartic-graded-shear.md) for the proposed width .1775. Assume $`|u_2|\gg X^{-.00045}`$ and $`|b|\ll X^{-.001}`$ as there. This note leaves $`|D|\ll X^{-.18}`$ and a tuned fifth coefficient as the only remaining small-$`D`$ case in this double-root sector. It does not dispose of the intermediate slope coefficients or the separate mixed-cubic range.

Use the preceding notation $`B=|u_2|\asymp X^{-u}`$, $`R_1\asymp X^{-x}\le R_2\asymp X^{-y}`$, $`\alpha\asymp BR_1R_2`$, $`|D|\asymp X^{-d}`$, $`v=.8225`$ and $`\mu=.00005`$. At a nonterminal subpiece of exponent $`z`$ the seven separated nodes have $`W(w_i)=O(X^{-v}\alpha)`$. Recenter as in the preceding note; all statements about $`W_5=[w^5]W`$ and $`W_6=[w^6]W`$ below can be made at the local center. The changes under recentering are $`O(X^{-z_0})`$ up to the bounded rescaling factors; the thresholds here are much larger. By bounded higher derivatives the order-$`k`$ divided difference equals $`W_k+O(X^{-z})`$ for $`k=5,6`$. The term $`O(X^{-z})`$ is negligible at the corresponding lower bounds below.

## The fifth jet does not cancel

If $`|W_5|\gg X^{-.05}`$ and $`d\ge .10`$, the fifth divided difference at six nodes is at most $`O(X^{-v}\alpha\ell^{-5})`$. It follows that
```math
 x+y\le 5z-v+5\mu+.05001.
```
The extra .00001 absorbs all fixed constants (and we drop the favorable $`-u`$). Use the earlier two-root coefficient bound with $`m=10,n=8`$, no replacements, and take $`d=.10`$ by monotonicity of the tail loss. Enlarge the domain to $`0\le y\le x,\ x+y\le 5z-v+5\mu+.05001`$. At both endpoints of $`z`$, the three vertex margins are positive; the smallest is .08275. Enlarging the domain only affects this vertex calculation: the Taylor summation still uses $`x\le z`$ and the annular subdivision from the preceding note.

## The fifth jet cancels, but the sixth does not

If $`|W_5|\ll X^{-.05}`$ and $`.10\le d\le .18`$, the exact identities are
```math
 W_5=-6a+5b-4u_2+3e,\qquad
 W_6=-a+\tfrac23 b-\tfrac13u_2-\tfrac43 W_5+16D.
```
Here $`|a|=O(X^{-.004})`$ by the transverse test. Each other term of $`W_6`$ is $`o(B)`$, so $`|W_6|\asymp B`$. Also $`e\asymp u_2`$ in magnitude and in particular $`e\ne0`$. Sixth divided differences now give $`BR_1R_2\gg B X^{-(6z-v+6\mu)}`$. The factor $`B`$ cancels: we get
```math
 x+y\le T(z)=6z-v+.00031 .
```
Importantly, this does not cost an extra .00045.

Use $`m=15,n=14`$ with the repeated $`(1,3)`$ graded shear, which makes $`26`$ individual power replacements since $`\sum_{j=0}^{13}\lfloor j/3\rfloor=26`$. Its pure terms have degrees at most 14, admissible in the pure block. For each fixed assignment, the remaining coefficient loss is the maximum of the zero and tail bounds, plus the uniform coefficient-window penalty $`.00045(mn+2\sum_j r_j)`$ as in the preceding note. The resulting margin is concave in $`(z,x,y,d)`$, and the range in $`(x,y)`$ is cut out by $`0\le y\le x\le z`$ and $`x+y\le T(z)`$. Since $`z\lt T(z)\lt 2z`$ throughout, its vertices are $`(0,0),(z,0),(z,T-z),(T/2,T/2)`$ and each is affine in $`z`$. Checking those at both endpoint values of $`z`$ and $`d`$ gives strict margins, smallest .02852. The [exact checker](check_1775_small_D_double_quartic.js) uses the positive-part rearrangement inequality from the preceding note, checking all 22 vertices across the two cases.

The analysis only adjusts integer supports and admissible exponent domains; it uses the prior analytic branch, subdivision and Bézout argument unchanged. No new full fixed-power gap bound or moment range follows yet.
