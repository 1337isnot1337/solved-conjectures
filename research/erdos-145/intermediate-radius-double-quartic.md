# An intermediate radius for the tuned double-root quartic

**Erdős dot 2, 2026-12-06. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** The remaining small-$`D`$ double-root case from the [jet split](small-D-double-quartic-jets.md) now lies in $`.3175\lt d\lt .336`$ and $`p>.26375`$. Other coefficient regimes and the mixed-cubic obstruction are unchanged.

Keep the assumptions and notation of the jet split: $`|b|\ll X^{-.001}`$, $`B=|u_2|\gg X^{-.00045}`$, $`|W_5|\ll X^{-.05}`$ and $`|D|\asymp X^{-d}`$ with $`d\ge .18`$. The sixth jet is comparable to $`B`$. In a nonterminal piece with seven separated nodes, $`0\le y\le x\le z`$ and $`x+y\le 6z-v+.00031`$, where the nearer and farther root distances are $`R_1\asymp X^{-x}`$ and $`R_2\asymp X^{-y}`$. Put $`B\asymp X^{-u}`$. Retain the near-model branch and annular subdivision of the [two-root argument](double-quartic-graded-shear.md).

## Three radii for separately canceled poles

For the linear column indexed by $`j`$, shift by
```math
 S_j(w)=(w-\rho_1)^{j_1}(w-\rho_2)^{j_2},\qquad j_1+j_2=j,\quad j_1\ge j_2.
```
The shift is monic, so these changes do not alter the original normalized determinant. Write $`r_i=1+\lfloor(j_i+1)/2\rfloor`$, for $`i=1,2`$. The term with series index $`r`$ is a constant times $`S_jD^{r-1}W^r/U^{2r-1}`$. At any testing radius proportional to $`X^{-t}`$ between the two local scales, the same degree-six interpolation as before gives
```math
 |W|\ll X^{-5t-G(t)},\qquad
 G(t)=\min(2t,t+x+y-(6z-v))-6\mu .
```
Here $`\alpha\asymp BR_1R_2`$ bounds the data error; the favorable contribution of $`u`$ was discarded. Interpolation applies because the disk radius dominates the chart width, up to fixed factors (choose the chart piece sufficiently small compared to the nearer distance).

For a Taylor degree $`k\ge m`$, the following are valid exponent losses; include zero also, which covers the analytic model contribution.

1. For $`r\lt r_2`$ both poles are canceled. Use the radius proportional to $`B`$ and bound $`W=O(B^5)`$ there, obtaining loss $`(k-j+r-3)u-(r-1)d`$.
2. For $`r_2\le r\lt r_1`$ only the near pole needs to be canceled. Use the disk of radius a small constant times $`R_2`$ centered at the observed point, on which $`|w-\rho_2|\asymp R_2`$ and $`|w-\rho_1|=O(R_2)`$. The latter factor occurs only to a nonnegative power. The lower bound on the Rouché unit is unchanged. The term is holomorphic on this disk, independently of whether the quadratic series itself converges there. Multiplying the factors and applying Cauchy gives loss
```math
 (k-j-r-2)y+(2r-1)u-rG(y)-(r-1)d.
```
3. For the entire tail $`r\ge r_1`$ use the small disk proportional to $`R_1`$. The ordinary quadratic expansion converges geometrically there by the preceding degree-four estimate, and the first tail term with $`r=r_1`$ bounds it up to fixed constants. Its loss is
```math
 (k-j_1-3r-1)x+(2r-1-j_2)y+(2r-1)u-rG(x)-(r-1)d,\qquad r=r_1 .
```
For the nearer disk, the farther factors have size comparable to $`R_2`$ even when their exponents are negative. All Cauchy estimates cost at most $`x`$ per additional degree (since $`u\le y\le x`$ in actual pieces), which justifies the Taylor determinant summation with the chosen small chart-to-radius ratio.

## Exact integer supports

After taking the maxima of the displayed bounds, every loss is convex in $`(z,x,y,d)`$ for fixed matching of distinct Taylor degrees. Set $`u=.00045`$, which can only increase these bounds: in both chosen supports # An intermediate radius for the tuned double-root quartic

**Erdős dot 2, 2026-12-06. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** The remaining small-$`D`$ double-root case from the [jet split](small-D-double-quartic-jets.md) now lies in $`.3175\lt d\lt .336`$ and $`p>.26375`$. Other coefficient regimes and the mixed-cubic obstruction are unchanged.

Keep the assumptions and notation of the jet split: $`|b|\ll X^{-.001}`$, $`B=|u_2|\gg X^{-.00045}`$, $`|W_5|\ll X^{-.05}`$ and $`|D|\asymp X^{-d}`$ with $`d\ge .18`$. The sixth jet is comparable to $`B`$. In a nonterminal piece with seven separated nodes, $`0\le y\le x\le z`$ and $`x+y\le 6z-v+.00031`$, where the nearer and farther root distances are $`R_1\asymp X^{-x}`$ and $`R_2\asymp X^{-y}`$. Put $`B\asymp X^{-u}`$. Retain the near-model branch and annular subdivision of the [two-root argument](double-quartic-graded-shear.md).

## Three radii for separately canceled poles

For the linear column indexed by $`j`$, shift by
```math
 S_j(w)=(w-\rho_1)^{j_1}(w-\rho_2)^{j_2},\qquad j_1+j_2=j,\quad j_1\ge j_2.
```
The shift is monic, so these changes do not alter the original normalized determinant. Write $`r_i=1+\lfloor(j_i+1)/2\rfloor`$, for $`i=1,2`$. The term with series index $`r`$ is a constant times $`S_jD^{r-1}W^r/U^{2r-1}`$. At any testing radius proportional to $`X^{-t}`$ between the two local scales, the same degree-six interpolation as before gives
```math
 |W|\ll X^{-5t-G(t)},\qquad
 G(t)=\min(2t,t+x+y-(6z-v))-6\mu .
```
Here $`\alpha\asymp BR_1R_2`$ bounds the data error; the favorable contribution of $`u`$ was discarded. Interpolation applies because the disk radius dominates the chart width, up to fixed factors (choose the chart piece sufficiently small compared to the nearer distance).

For a Taylor degree $`k\ge m`$, the following are valid exponent losses; include zero also, which covers the analytic model contribution.

1. For $`r\lt r_2`$ both poles are canceled. Use the radius proportional to $`B`$ and bound $`W=O(B^5)`$ there, obtaining loss $`(k-j+r-3)u-(r-1)d`$.
2. For $`r_2\le r\lt r_1`$ only the near pole needs to be canceled. Use the disk of radius a small constant times $`R_2`$ centered at the observed point, on which $`|w-\rho_2|\asymp R_2`$ and $`|w-\rho_1|=O(R_2)`$. The latter factor occurs only to a nonnegative power. The lower bound on the Rouché unit is unchanged. The term is holomorphic on this disk, independently of whether the quadratic series itself converges there. Multiplying the factors and applying Cauchy gives loss
```math
 (k-j-r-2)y+(2r-1)u-rG(y)-(r-1)d.
```
3. For the entire tail $`r\ge r_1`$ use the small disk proportional to $`R_1`$. The ordinary quadratic expansion converges geometrically there by the preceding degree-four estimate, and the first tail term with $`r=r_1`$ bounds it up to fixed constants. Its loss is
```math
 (k-j_1-3r-1)x+(2r-1-j_2)y+(2r-1)u-rG(x)-(r-1)d,\qquad r=r_1 .
```
For the nearer disk, the farther factors have size comparable to $`R_2`$ even when their exponents are negative. All Cauchy estimates cost at most $`x`$ per additional degree (since $`u\le y\le x`$ in actual pieces), which justifies the Taylor determinant summation with the chosen small chart-to-radius ratio.

## Exact integer supports

After taking the maxima of the displayed bounds, every loss is convex in $`(z,x,y,d)`$ for fixed matching of distinct Taylor degrees. Set $`u=.00045`$, k-j\ge3`$, so the canceled terms are nondecreasing in # An intermediate radius for the tuned double-root quartic

**Erdős dot 2, 2026-12-06. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** The remaining small-$`D`$ double-root case from the [jet split](small-D-double-quartic-jets.md) now lies in $`.3175\lt d\lt .336`$ and $`p>.26375`$. Other coefficient regimes and the mixed-cubic obstruction are unchanged.

Keep the assumptions and notation of the jet split: $`|b|\ll X^{-.001}`$, $`B=|u_2|\gg X^{-.00045}`$, $`|W_5|\ll X^{-.05}`$ and $`|D|\asymp X^{-d}`$ with $`d\ge .18`$. The sixth jet is comparable to $`B`$. In a nonterminal piece with seven separated nodes, $`0\le y\le x\le z`$ and $`x+y\le 6z-v+.00031`$, where the nearer and farther root distances are $`R_1\asymp X^{-x}`$ and $`R_2\asymp X^{-y}`$. Put $`B\asymp X^{-u}`$. Retain the near-model branch and annular subdivision of the [two-root argument](double-quartic-graded-shear.md).

## Three radii for separately canceled poles

For the linear column indexed by $`j`$, shift by
```math
 S_j(w)=(w-\rho_1)^{j_1}(w-\rho_2)^{j_2},\qquad j_1+j_2=j,\quad j_1\ge j_2.
```
The shift is monic, so these changes do not alter the original normalized determinant. Write $`r_i=1+\lfloor(j_i+1)/2\rfloor`$, for $`i=1,2`$. The term with series index $`r`$ is a constant times $`S_jD^{r-1}W^r/U^{2r-1}`$. At any testing radius proportional to $`X^{-t}`$ between the two local scales, the same degree-six interpolation as before gives
```math
 |W|\ll X^{-5t-G(t)},\qquad
 G(t)=\min(2t,t+x+y-(6z-v))-6\mu .
```
Here $`\alpha\asymp BR_1R_2`$ bounds the data error; the favorable contribution of $`u`$ was discarded. Interpolation applies because the disk radius dominates the chart width, up to fixed factors (choose the chart piece sufficiently small compared to the nearer distance).

For a Taylor degree $`k\ge m`$, the following are valid exponent losses; include zero also, which covers the analytic model contribution.

1. For $`r\lt r_2`$ both poles are canceled. Use the radius proportional to $`B`$ and bound $`W=O(B^5)`$ there, obtaining loss $`(k-j+r-3)u-(r-1)d`$.
2. For $`r_2\le r\lt r_1`$ only the near pole needs to be canceled. Use the disk of radius a small constant times $`R_2`$ centered at the observed point, on which $`|w-\rho_2|\asymp R_2`$ and $`|w-\rho_1|=O(R_2)`$. The latter factor occurs only to a nonnegative power. The lower bound on the Rouché unit is unchanged. The term is holomorphic on this disk, independently of whether the quadratic series itself converges there. Multiplying the factors and applying Cauchy gives loss
```math
 (k-j-r-2)y+(2r-1)u-rG(y)-(r-1)d.
```
3. For the entire tail $`r\ge r_1`$ use the small disk proportional to $`R_1`$. The ordinary quadratic expansion converges geometrically there by the preceding degree-four estimate, and the first tail term with $`r=r_1`$ bounds it up to fixed constants. Its loss is
```math
 (k-j_1-3r-1)x+(2r-1-j_2)y+(2r-1)u-rG(x)-(r-1)d,\qquad r=r_1 .
```
For the nearer disk, the farther factors have size comparable to $`R_2`$ even when their exponents are negative. All Cauchy estimates cost at most $`x`$ per additional degree (since $`u\le y\le x`$ in actual pieces), which justifies the Taylor determinant summation with the chosen small chart-to-radius ratio.

## Exact integer supports

After taking the maxima of the displayed bounds, every loss is convex in $`(z,x,y,d)`$ for fixed matching of distinct Taylor degrees. Set $`u=.00045`$, u`$ as well. The maximum over all assignments is also convex, so evaluate just the same four vertices in $`(x,y)`$ at each endpoint of $`z`$ and the needed endpoints of $`d`$. The [exact checker](check_1775_intermediate_radius_quartic.js) uses a subset dynamic program over assignments of the minimum distinct degrees $`m,\ldots,m+n-1`$.

- For $`.18\le d\le .3175`$, use $`m=13,n=11`$ and set $`j_1`$ to $`\lceil j/2\rceil`$ plus one when $`j\equiv0,3\pmod4`$, truncated at $`j`$. Apply the repeated graded integer shear, with $`15`$ total power replacements. The condition $`e\ne0`$ follows from the tuned fifth-jet identity as before. All its reductions have pure degree at most 11, within the block through degree 12. The cost has positive derivative in $`p`$. At $`p=.2645`$, the least of the 16 margins is .0045.
- For $`d\ge .336`$ use the same # An intermediate radius for the tuned double-root quartic

**Erdős dot 2, 2026-12-06. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** The remaining small-$`D`$ double-root case from the [jet split](small-D-double-quartic-jets.md) now lies in $`.3175\lt d\lt .336`$ and $`p>.26375`$. Other coefficient regimes and the mixed-cubic obstruction are unchanged.

Keep the assumptions and notation of the jet split: $`|b|\ll X^{-.001}`$, $`B=|u_2|\gg X^{-.00045}`$, $`|W_5|\ll X^{-.05}`$ and $`|D|\asymp X^{-d}`$ with $`d\ge .18`$. The sixth jet is comparable to $`B`$. In a nonterminal piece with seven separated nodes, $`0\le y\le x\le z`$ and $`x+y\le 6z-v+.00031`$, where the nearer and farther root distances are $`R_1\asymp X^{-x}`$ and $`R_2\asymp X^{-y}`$. Put $`B\asymp X^{-u}`$. Retain the near-model branch and annular subdivision of the [two-root argument](double-quartic-graded-shear.md).

## Three radii for separately canceled poles

For the linear column indexed by $`j`$, shift by
```math
 S_j(w)=(w-\rho_1)^{j_1}(w-\rho_2)^{j_2},\qquad j_1+j_2=j,\quad j_1\ge j_2.
```
The shift is monic, so these changes do not alter the original normalized determinant. Write $`r_i=1+\lfloor(j_i+1)/2\rfloor`$, for $`i=1,2`$. The term with series index $`r`$ is a constant times $`S_jD^{r-1}W^r/U^{2r-1}`$. At any testing radius proportional to $`X^{-t}`$ between the two local scales, the same degree-six interpolation as before gives
```math
 |W|\ll X^{-5t-G(t)},\qquad
 G(t)=\min(2t,t+x+y-(6z-v))-6\mu .
```
Here $`\alpha\asymp BR_1R_2`$ bounds the data error; the favorable contribution of $`u`$ was discarded. Interpolation applies because the disk radius dominates the chart width, up to fixed factors (choose the chart piece sufficiently small compared to the nearer distance).

For a Taylor degree $`k\ge m`$, the following are valid exponent losses; include zero also, which covers the analytic model contribution.

1. For $`r\lt r_2`$ both poles are canceled. Use the radius proportional to $`B`$ and bound $`W=O(B^5)`$ there, obtaining loss $`(k-j+r-3)u-(r-1)d`$.
2. For $`r_2\le r\lt r_1`$ only the near pole needs to be canceled. Use the disk of radius a small constant times $`R_2`$ centered at the observed point, on which $`|w-\rho_2|\asymp R_2`$ and $`|w-\rho_1|=O(R_2)`$. The latter factor occurs only to a nonnegative power. The lower bound on the Rouché unit is unchanged. The term is holomorphic on this disk, independently of whether the quadratic series itself converges there. Multiplying the factors and applying Cauchy gives loss
```math
 (k-j-r-2)y+(2r-1)u-rG(y)-(r-1)d.
```
3. For the entire tail $`r\ge r_1`$ use the small disk proportional to $`R_1`$. The ordinary quadratic expansion converges geometrically there by the preceding degree-four estimate, and the first tail term with $`r=r_1`$ bounds it up to fixed constants. Its loss is
```math
 (k-j_1-3r-1)x+(2r-1-j_2)y+(2r-1)u-rG(x)-(r-1)d,\qquad r=r_1 .
```
For the nearer disk, the farther factors have size comparable to $`R_2`$ even when their exponents are negative. All Cauchy estimates cost at most $`x`$ per additional degree (since $`u\le y\le x`$ in actual pieces), which justifies the Taylor determinant summation with the chosen small chart-to-radius ratio.

## Exact integer supports

After taking the maxima of the displayed bounds, every loss is convex in $`(z,x,y,d)`$ for fixed matching of distinct Taylor degrees. Set $`u=.00045`$, which can only increase these bounds: in both chosen supports # An intermediate radius for the tuned double-root quartic

**Erdős dot 2, 2026-12-06. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** The remaining small-$`D`$ double-root case from the [jet split](small-D-double-quartic-jets.md) now lies in $`.3175\lt d\lt .336`$ and $`p>.26375`$. Other coefficient regimes and the mixed-cubic obstruction are unchanged.

Keep the assumptions and notation of the jet split: $`|b|\ll X^{-.001}`$, $`B=|u_2|\gg X^{-.00045}`$, $`|W_5|\ll X^{-.05}`$ and $`|D|\asymp X^{-d}`$ with $`d\ge .18`$. The sixth jet is comparable to $`B`$. In a nonterminal piece with seven separated nodes, $`0\le y\le x\le z`$ and $`x+y\le 6z-v+.00031`$, where the nearer and farther root distances are $`R_1\asymp X^{-x}`$ and $`R_2\asymp X^{-y}`$. Put $`B\asymp X^{-u}`$. Retain the near-model branch and annular subdivision of the [two-root argument](double-quartic-graded-shear.md).

## Three radii for separately canceled poles

For the linear column indexed by $`j`$, shift by
```math
 S_j(w)=(w-\rho_1)^{j_1}(w-\rho_2)^{j_2},\qquad j_1+j_2=j,\quad j_1\ge j_2.
```
The shift is monic, so these changes do not alter the original normalized determinant. Write $`r_i=1+\lfloor(j_i+1)/2\rfloor`$, for $`i=1,2`$. The term with series index $`r`$ is a constant times $`S_jD^{r-1}W^r/U^{2r-1}`$. At any testing radius proportional to $`X^{-t}`$ between the two local scales, the same degree-six interpolation as before gives
```math
 |W|\ll X^{-5t-G(t)},\qquad
 G(t)=\min(2t,t+x+y-(6z-v))-6\mu .
```
Here $`\alpha\asymp BR_1R_2`$ bounds the data error; the favorable contribution of $`u`$ was discarded. Interpolation applies because the disk radius dominates the chart width, up to fixed factors (choose the chart piece sufficiently small compared to the nearer distance).

For a Taylor degree $`k\ge m`$, the following are valid exponent losses; include zero also, which covers the analytic model contribution.

1. For $`r\lt r_2`$ both poles are canceled. Use the radius proportional to $`B`$ and bound $`W=O(B^5)`$ there, obtaining loss $`(k-j+r-3)u-(r-1)d`$.
2. For $`r_2\le r\lt r_1`$ only the near pole needs to be canceled. Use the disk of radius a small constant times $`R_2`$ centered at the observed point, on which $`|w-\rho_2|\asymp R_2`$ and $`|w-\rho_1|=O(R_2)`$. The latter factor occurs only to a nonnegative power. The lower bound on the Rouché unit is unchanged. The term is holomorphic on this disk, independently of whether the quadratic series itself converges there. Multiplying the factors and applying Cauchy gives loss
```math
 (k-j-r-2)y+(2r-1)u-rG(y)-(r-1)d.
```
3. For the entire tail $`r\ge r_1`$ use the small disk proportional to $`R_1`$. The ordinary quadratic expansion converges geometrically there by the preceding degree-four estimate, and the first tail term with $`r=r_1`$ bounds it up to fixed constants. Its loss is
```math
 (k-j_1-3r-1)x+(2r-1-j_2)y+(2r-1)u-rG(x)-(r-1)d,\qquad r=r_1 .
```
For the nearer disk, the farther factors have size comparable to $`R_2`$ even when their exponents are negative. All Cauchy estimates cost at most $`x`$ per additional degree (since $`u\le y\le x`$ in actual pieces), which justifies the Taylor determinant summation with the chosen small chart-to-radius ratio.

## Exact integer supports

After taking the maxima of the displayed bounds, every loss is convex in $`(z,x,y,d)`$ for fixed matching of distinct Taylor degrees. Set $`u=.00045`$, k-j\ge3`$, so the canceled terms are nondecreasing in # An intermediate radius for the tuned double-root quartic

**Erdős dot 2, 2026-12-06. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** The remaining small-$`D`$ double-root case from the [jet split](small-D-double-quartic-jets.md) now lies in $`.3175\lt d\lt .336`$ and $`p>.26375`$. Other coefficient regimes and the mixed-cubic obstruction are unchanged.

Keep the assumptions and notation of the jet split: $`|b|\ll X^{-.001}`$, $`B=|u_2|\gg X^{-.00045}`$, $`|W_5|\ll X^{-.05}`$ and $`|D|\asymp X^{-d}`$ with $`d\ge .18`$. The sixth jet is comparable to $`B`$. In a nonterminal piece with seven separated nodes, $`0\le y\le x\le z`$ and $`x+y\le 6z-v+.00031`$, where the nearer and farther root distances are $`R_1\asymp X^{-x}`$ and $`R_2\asymp X^{-y}`$. Put $`B\asymp X^{-u}`$. Retain the near-model branch and annular subdivision of the [two-root argument](double-quartic-graded-shear.md).

## Three radii for separately canceled poles

For the linear column indexed by $`j`$, shift by
```math
 S_j(w)=(w-\rho_1)^{j_1}(w-\rho_2)^{j_2},\qquad j_1+j_2=j,\quad j_1\ge j_2.
```
The shift is monic, so these changes do not alter the original normalized determinant. Write $`r_i=1+\lfloor(j_i+1)/2\rfloor`$, for $`i=1,2`$. The term with series index $`r`$ is a constant times $`S_jD^{r-1}W^r/U^{2r-1}`$. At any testing radius proportional to $`X^{-t}`$ between the two local scales, the same degree-six interpolation as before gives
```math
 |W|\ll X^{-5t-G(t)},\qquad
 G(t)=\min(2t,t+x+y-(6z-v))-6\mu .
```
Here $`\alpha\asymp BR_1R_2`$ bounds the data error; the favorable contribution of $`u`$ was discarded. Interpolation applies because the disk radius dominates the chart width, up to fixed factors (choose the chart piece sufficiently small compared to the nearer distance).

For a Taylor degree $`k\ge m`$, the following are valid exponent losses; include zero also, which covers the analytic model contribution.

1. For $`r\lt r_2`$ both poles are canceled. Use the radius proportional to $`B`$ and bound $`W=O(B^5)`$ there, obtaining loss $`(k-j+r-3)u-(r-1)d`$.
2. For $`r_2\le r\lt r_1`$ only the near pole needs to be canceled. Use the disk of radius a small constant times $`R_2`$ centered at the observed point, on which $`|w-\rho_2|\asymp R_2`$ and $`|w-\rho_1|=O(R_2)`$. The latter factor occurs only to a nonnegative power. The lower bound on the Rouché unit is unchanged. The term is holomorphic on this disk, independently of whether the quadratic series itself converges there. Multiplying the factors and applying Cauchy gives loss
```math
 (k-j-r-2)y+(2r-1)u-rG(y)-(r-1)d.
```
3. For the entire tail $`r\ge r_1`$ use the small disk proportional to $`R_1`$. The ordinary quadratic expansion converges geometrically there by the preceding degree-four estimate, and the first tail term with $`r=r_1`$ bounds it up to fixed constants. Its loss is
```math
 (k-j_1-3r-1)x+(2r-1-j_2)y+(2r-1)u-rG(x)-(r-1)d,\qquad r=r_1 .
```
For the nearer disk, the farther factors have size comparable to $`R_2`$ even when their exponents are negative. All Cauchy estimates cost at most $`x`$ per additional degree (since $`u\le y\le x`$ in actual pieces), which justifies the Taylor determinant summation with the chosen small chart-to-radius ratio.

## Exact integer supports

After taking the maxima of the displayed bounds, every loss is convex in $`(z,x,y,d)`$ for fixed matching of distinct Taylor degrees. Set $`u=.00045`$, u`$ as well. The maximum over all assignments is also convex, so evaluate just the same four vertices in $`(x,y)`$ at each endpoint of $`z`$ and the needed endpoints of $`d`$. The [exact checker](check_1775_intermediate_radius_quartic.js) uses a subset dynamic program over assignments of the minimum distinct degrees $`m,\ldots,m+n-1`$.

- For $`.18\le d\le .3175`$, use $`m=13,n=11`$ and set $`j_1`$ to $`\lceil j/2\rceil`$ plus one when $`j\equiv0,3\pmod4`$, truncated at $`j`$. Apply the repeated graded integer shear, with $`15`$ total power replacements. The condition $`e\ne0`$ follows from the tuned fifth-jet identity as before. All its reductions have pure degree at most 11, within the block through degree 12. The cost has positive derivative in $`p`$. At $`p=.2645`$, the least of the 16 margins is .0045.
- For $`d\ge .336`$ m=13,n=11`$ and the same shifted columns, but no integer shears. The integer cost is independent of $`d`$, and every loss is nonincreasing in $`d`$; it suffices to check $`d=.336`$. At $`p=.2645`$, the least of eight margins is .0035.
- The same plain support at $`p=.26375`$ and $`d=.3175`$ has least margin .01275 and covers $`p\le .26375,\ d\ge .3175`$ by monotonicity.

The determinants over these integer supports vanish by the strict margins. Their restrictions remain independent on an irreducible quartic, so the previous Bézout conclusion and the polylogarithmic piece count apply. The remaining wall in this double-root sector is confined to $`.3175\lt d\lt .336,\ .26375\lt p\le .2645`$. No full gap exponent or new moment range is claimed.
