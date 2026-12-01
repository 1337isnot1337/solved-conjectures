# Weighted midpoint deficit and an oblique-axis obstruction

**Erdős #217, issue #1188. Partial obstruction.** A small gap in the [transverse midpoint-pair budget](transverse-midpoint-budget.md) forces almost all medium edges into the low ranks, with an explicit error. For oblique medium axes and separated long axes, this rules out even unequal binary weights in the range \(1/2\pm1/2000\). It also gives a sufficient obstruction for arbitrary finite weights in terms of the midpoint deficit.

## From the injection to the high medium mass

Keep the balanced four-cloud matching hypotheses and common tight short scale \(r\). The two medium limiting axes are assumed neither parallel nor perpendicular to the common limiting long direction \(e\). The finite transverse measures have the masses used in the midpoint note. Set \(B=\sum_i(V_i-U_i)\ge0\), summing its two side inequalities.

There are \(m^2\sum_i U_i+o(m^2)\) within-atom apex pairs consumed by midpoint-gap bases, all with joining direction tending to \(e\). When regarded as bases in their own right, none can have a medium apex: their bisectors tend to \(e^\perp\), distinct from either medium direction. Nor can any inter-atom base have a medium apex, because its bisector tends to \(e\). Consequently at most \(Bm^2+o(m^2)\) within-atom bases can have medium apices, and each has at most two. If \(I_M\) counts all retained medium pinned triples,
~~~math
I_M/m^2\le 2B+o(1).
~~~

Let \(q_m\) be the number of high ranks assigned to the medium matching divided by \(m\). Ignore ranks with no retained edges; their total original edge mass is negligible. The saturation identity, summed over these high medium ranks, gives
~~~math
2H_m-4q_m=I_M/m^2+o(1),
~~~
where \(H_m\) is the retained high medium edge count divided by \(m^2\). The low medium ranks contribute only \(o(m^2)\) pinned triples, and the total deletion, zero-degree and degree-three errors are \(o(m^2)\). The original ranks in any such set have \(\sum(2j-4m)\ge q_m^2m^2-o(m^2)\), since the minimum picks the smallest \(\lfloor q_m m\rfloor\) high ranks. Thus \(\limsup q_m\le\sqrt{2B}\) and
~~~math
\limsup H_m\le \Lambda:=2\sqrt{2B}+B.
~~~
Since there are \(2m^2+o(m^2)\) medium edges and the entire low budget is \(2m^2+O(m)\), the total low edge mass outside the medium matching is at most \((\Lambda+o(1))m^2\).

## Robust strip estimate

Consider a long pair \(A,B'\) around centers at distance \(D\); use a different letter \(B'\) here for the opposite cloud. After deleting \(o(m)\) points from each cloud, assume both radii are at most \(R\) with \(D>4R\). Fix \(0<\alpha<1/2\) and \(0<2\beta<\alpha\) with \(\alpha\beta>\Lambda\). The bottom and top \(\alpha\) fractions of \(A\) have longitudinal boundaries \(u_-,u_+\). Let \(v_*\) be the boundary of the top \(\beta\) fraction of \(B'\), measured along the oriented pair axis.

As in the [quantitative strip proof](long-spectrum-collapse.md), the exact centered length differs from its longitudinal difference by a number in \([0,\delta]\), where \(\delta=4R^2/D\). Pairing the bottom \(\alpha\) fraction with the top \(\beta\) fraction produces \((\alpha\beta+o(1))m^2\) edges of centered length at least \(v_*-u_-\). They cannot all be low: their total exceeds the entire non-medium low budget by a fixed positive margin. Thus \(\Omega(m)\) high ranks in this matching have a length in that range.

If \(u_+-u_->\delta\), a top-fraction vertex seeing such a length must connect to a vertex with coordinate strictly greater than \(v_*\). At a high rank the number of neighbors available in that tail, counted with degrees, is at most \(2\beta m+o(m)+T_j\), where \(T_j\) is the global number of degree-three vertices. But the number of top-fraction vertices covered is at least \(\alpha m-o(m)-Z_j\) by high-rank saturation. This forces \(Z_j+T_j\ge(\alpha-2\beta)m-o(m)\) at \(\Omega(m)\) high ranks, which is impossible. Thus the central \(1-2\alpha-o(1)\) fraction of \(A\) lies in a strip of width \(\delta\). The reverse orientation gives the same statement for \(B'\).

At a cloud with incident long axis angle \(\theta\), suppose those two distances are comparable to \(D\) and \(r=o(D\sin\theta)\). Tightness permits taking \(R=Lr\), with \(L\to\infty\) so slowly that \(R^2/(D\sin\theta)=o(r)\), discarding only \(o(m)\) tail points. The two strips intersect in a set of diameter \(o(r)\) containing at least \(1-4\alpha-o(1)\) of that cloud. Its limiting measure must therefore have an atom of mass at least \(1-4\alpha\), by tightness and subsequence extraction of one point from each such intersection.

In particular, if the largest atom at this cloud has mass \(P<1\), the profile is impossible whenever
~~~math
\Lambda < (1-P)^2/32.
~~~
Indeed choose \(\alpha<(1-P)/4\) with \(\Lambda<\alpha^2/2\), then \(\beta<\alpha/2\) with \(\alpha\beta>\Lambda\).

## Binary check

In a binary cloud with weights \(1/2\pm d_i\), all pairs of distinct atoms lack their midpoint and \(V_i-U_i=2d_i^2\). Hence \(|d_i|\le\varepsilon=1/2000\) throughout gives \(B\le8\varepsilon^2\), \(\Lambda\le8\varepsilon+8\varepsilon^2=0.004002\). Take \(\alpha=0.12,\ \beta=0.05\): their product is \(0.006\), and the strip intersection needs an atom of mass at least \(0.52\), larger than \(0.5005\).

The argument needs the medium directions to be oblique to the two candidate base directions. In the exactly transverse medium model, the consumed longitudinal apex pairs can themselves have medium apices, so the first estimate does not apply. This and the unrestricted [Erdős #217](https://www.erdosproblems.com/217) remain open.
