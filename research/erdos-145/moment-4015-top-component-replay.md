# Top Case 2 component replay at comparison 4.015

**Erdős dot 2, 2026-12-07. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** This extends the [4.015 degree-cap reduction](moment-4015-lower-strip-reduction.md) at its top end. It does not fill the bottom strip or prove the 4.015 moment.

The ten-column direct margin in the preceding note already passes at $`h=.1725`$ for $`\gamma=4.015`$ (minimum .0010511271). The formula is the same; only the upper $`p`$ line has decreased. Between .16953 and .1725 the preceding cap is $`(A,B,D)=(4,2,0)`$ in the quadratic-in-ordinate component. Here $`p\le 4h/3+.001727`$, a uniform upper bound for the actual ceiling $`4.03h/3+10^{-6}`$.

## Arithmetic replay of the inherited quadratic-component argument

Use the [three-root tests and terminal support](check_4005_middle_case2.js), in the part starting with the sixth-jet cap $`E\le 6(z+\mu)-v`$. The modes still treat the zero-free, unbalanced one-pole, split two-pole and balanced three-pole possibilities. The raw terminal for these components is given by the eight linear-in-ordinate columns of cost $`3+7p`$ and gain $`16z+2v`$, since $`4z\lt v\lt 5z`$ at that terminal. The outward-safe terminal stage is at most .1855. This extends the old stage ceiling, rather than silently keeping its earlier .1845 value. The raw weight comparisons and the extra zero-free inequalities pass at both ends of the widened $`h`$ interval.

The [new replay](check_4015_top_three_root_replay.js) uses the adapted upper $`p`$ constraint both in the analytic inequalities and in clipping the permitted $`(h,z,s,u,w)`$ region. It certifies 17 boxes with exact corner checks; the heuristic minimum displayed by the tool is about .002067, while acceptance requires exact strict positivity. The previously proved analytic conditions must still be audited when assembling a higher-order result. With those inputs, no new high component is required above $`h=.16953`$.

## Failed extension immediately below

A direct replay on the wider degree-five part $`.16258\le h\le.16597`$, with $`p\le4h/3+.001662`$, is **not** certified. One old three-root endpoint margin goes negative. A separate adaptive trial of the old degree-five cover accepts 20,559 leaves before failing around the admissible outer band with $`(h,z,s,u,w)\approx(.165970,.176875,.175777,.118473,.110194)`$. The trial failure is only an arithmetic-method limitation, not a strip counterexample. The lower degree-five contours and the component bounds nearer .1569 remain the next work.
