# Collinear separated four-cloud limits must have equal center gaps

**Erdős #217, issue #1188. Partial obstruction.** If four separated, nearly equal clouds have four distinct collinear limiting centers, their consecutive center gaps must be equal in the limit. No matching-palette assumption is made. A maximal non-progression tie pattern is ruled out by an exact rank-and-apex certificate.

## Which palettes can coexist?

Normalize by the diameter of the centers, assume convergence to four distinct points on a line, and order them as \(0,1,2,3\). Write their consecutive gaps as \(a,b,c>0\). The cloud radii are negligible compared with the center diameter, so each retained exact cross length can occur only on center pairs whose limiting lengths agree. Internal lengths form a separate category. Outliers, if any, number \(o(n)\). The six limiting cross lengths are
~~~math
a,\quad b,\quad c,\quad a+b,\quad b+c,\quad a+b+c.
~~~
The only possible ties among these expressions are equal individual gaps, \(a+b=b+c\) when \(a=c\), \(c=a+b\), and \(a=b+c\). In particular, if \(a,b,c\) are not all equal, their pair categories either refine one of the two following patterns (up to reversing the ordering), or are already matchings.

* If \(a=c\ne b\), the tied pairs are \(01,23\) and \(02,13\), with singletons \(12,03\). All categories are matchings.
* If \(a=b\ne c\) or \(b=c\ne a\), the only additional tie besides the consecutive equal gaps occurs when the remaining gap is twice the equal gap. In that case the maximal pattern is modeled by \((a,b,c)=(1,1,2)\) or its reversal. If the additive tie is absent, the categories refine this model by splitting one category.
* If \(a,b,c\) are distinct, the only possible collisions are the two additive equalities, and they cannot both hold. Either one yields a refinement of the \((1,1,2)\) pattern or its reversal. If neither holds, all categories are single pairs.

“Refine” suffices for the proof because an exact length is allowed to use any subset of the assigned category, including just one pair. The all-matching patterns are excluded at asymptotic balance by [the axis-free obstruction](matching-template-axis-free.md). There is also a direct exclusion at the stated 3% imbalance for the \(a=c\ne b\) pattern: its two disjoint exclusive pairs \(12,03\) and the matching-only palette satisfy the hypotheses of [the four-cloud matching-band contradiction](four-cloud-matching-bands.md). The same argument holds if the categories are further split, provided the lengths in each designated exclusive pair remain exclusive.

## Exact rejection of the non-progression star pattern

For gap tuple \((1,1,2)\), the maximal exact-length categories are
~~~text
internal only
01 and 12
02 and 23
03 only
13 only
~~~
Take \(m=n/4\), cloud sizes in \([0.97m,1.03m]\), and \(m\ge1000\). Use the rank-by-rank relaxation of [the path-band certificate](four-cloud-path-certificate.md), with bin width \(1/8\) in rank divided by \(m\). At any fixed distance a vertex has degree at most three. For each category, enumerate its neighboring-cloud degree vectors of total at most three. The two endpoint degree sums coincide on each pair. Each unordered base supports at most two apices, and a degree vector charges every unordered pair of neighbors to its own base type. These are necessary constraints for every realization, and do not assume every pair in a category uses a given length.

Use the same loss allowances as that certificate: at most \(m^2/1000\) total edge deletion, with at most \(m/10000\) dropped ranks and at most \(m/10000\) edge loss on each retained rank. Any sequence with \(o(n)\) outliers meets the bounds eventually by dropping the ranks whose outlier-edge loss exceeds \(m/10000\). The argument uses original rank multiplicities, not surviving counts.

The bundled [verification script](verify-collinear-star.py) assembles the inequalities from that established path-band generator and checks the supplied nonnegative integer row weights. Its exact separating margin is \(375593127021/800000>0\); no numerical solver is needed to verify. Permuting the four cloud labels covers the reversed pattern.

Thus a non-progression limit of four distinct collinear centers is impossible at this balance range. For \(a=b=c\), the unit band can contain the whole path \(01,12,23\), a pair of cross base types that is not covered by this certificate. Numerical attempts with the same relaxation and even reduced cross-base caps did not give a contradiction there. This leaves the equal-spaced collinear geometry, non-collinear collisions such as a square, and the unrestricted [Erdős #217](https://www.erdosproblems.com/217) open.
