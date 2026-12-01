# Separation alone excludes the balanced four-cloud matching template

**Erdős #217, issue #1188. Partial obstruction.** The [separated balanced matching obstruction](tight-scale-selection.md) does not need any prior hypotheses on the axes. The rank budget forces the four centers to be a rectangle up to an error comparable with the cloud radii. Its two possible aspect-ratio limits are both impossible.

## Separation forces all opposite lengths to agree

Assume four clouds of sizes \(m+o(m)\), with \(n=4m\), each contained in a ball of radius \(R_0\) around its center, where \(R_0=o(D_{\min})\) and \(D_{\min}\) is the smallest pair-center distance. Allow \(o(m)\) outliers and \(o(m^2)\) edge deletions. Require the retained exact lengths to be either internal only, or confined to a single one of the three cross matchings, as in [diagonal-band saturation](diagonal-band-saturation.md). In particular, a length in a cross matching may appear on just one of its two pairs.

Suppose that one cross pair has a numerical distance interval disjoint from its opposite pair. Every retained exact length on it is then exclusive to that pair. Each such high rank has degree zero at every vertex of the opposite pair. The total high zero-degree defect is \(o(m^2)\), so there are only \(o(m)\) such high ranks and they carry \(o(m^2)\) edges.

At a low rank \(j\) exclusive to one pair, counting on the smaller endpoint gives \(j-L_j\le m+o(m)+I_j\), where \(L_j\) is its deletion count and \(I_j\) its pinned count. This uses \(d\le1+\binom d2\) at each vertex. The errors sum to \(o(m^2)\) over low ranks. Thus for any fixed \(\eta>0\), all but \(o(m^2)\) of these edges use the prefix \(j\le(1+\eta)m\). That prefix has only \((1+\eta)^2m^2/2+o(m^2)\) edges; sending \(\eta\) to zero contradicts the required \(m^2+o(m^2)\) pair mass.

The distances of edges in any pair are within \(2R_0\) of its center distance. If the two opposite center distances differed by more than \(4R_0\) along an infinite subsequence, the preceding contradiction would apply there. Therefore all three opposite pairs of center distances agree to within \(4R_0\) eventually.

## The four centers are close to a rectangle

Write the four center vectors as
~~~math
g+x+y+z,\quad g+x-y-z,\quad g-x+y-z,\quad g-x-y+z.
~~~
This representation always exists by taking the corresponding signed averages. The opposite edge vectors, up to sign, are \(2(y\pm z)\), \(2(x\pm z)\), and \(2(x\pm y)\). The conclusion above gives
~~~math
\left|\,|u+v|-|u-v|\,\right|\le 2R_0
\qquad(\{u,v\}\subset\{x,y,z\}).
~~~
Multiplying by \(|u+v|+|u-v|\) yields \(|u\cdot v|\le R_0(|u|+|v|)\).

Permuting \(x,y,z\) only relabels the centers, so take \(|x|\ge|y|\ge|z|\). Since \(D_{\min}\le 2|y+z|\le 4|y|\), both \(|x|\) and \(|y|\) are much larger than \(R_0\). Their normalized dot product tends to zero. Also \(|x\cdot z|/|x|\le2R_0\) and \(|y\cdot z|/|y|\le2R_0\); two almost perpendicular projections bound \(|z|=O(R_0)\). The same dot-product bound shows that replacing \(y\) with its component perpendicular to \(x\) changes \(y\) by \(O(R_0)\). Thus all four centers are within \(O(R_0)\) of the corners of one rectangle, with both side lengths much larger than \(R_0\).

## Both aspect-ratio limits are impossible

Pass to a subsequence on which \(|y|/|x|\) has a limit and the axes converge up to sign.

* If the ratio tends to zero, the pairs with center vectors \(2(y\pm z)\) have a common medium direction transverse to \(x\). The other two matchings have a common long limit along \(x\). This is exactly the hypothesis of [tight-scale selection](tight-scale-selection.md), which already excludes the configuration.
* If the ratio stays positive, every pair of incident matching axes at every cloud stays uniformly nonparallel. This is true for the exact limiting rectangle: the two sides and any incident diagonal are mutually nonparallel. At least two cross matchings have positive limiting high mass, because the cross edge mass is \(6m^2+o(m^2)\), the low budget is \(2m^2+O(m)\), and any one matching carries only \(2m^2+o(m^2)\) edges. Apply the [two-annulus quantile argument](tight-scale-selection.md) to these two active matchings. It uses only their positive high masses and nonparallel incident axes, not a designation as long and medium. It selects a common tight short scale with a nontrivial limit. Now the [extreme-offset lemma](extreme-offset-collapse.md) flattens every positive-high matching in its own axes, independent of axis labels. Two nonparallel axes collapse every cloud to a point, contradicting nontriviality.

This proves the exclusion under separation, asymptotic balance, and the exact matching-palette reduction with subquadratic error. It does not show that general crescents have such a reduction. The unrestricted [Erdős #217](https://www.erdosproblems.com/217) remains open.
