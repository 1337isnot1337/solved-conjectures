# Group-product models cannot sustain a linear Euclidean palette

Partial result for the [Erdős–Davies conjecture (#657)](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The [reflection checkpoint](reflection-energy.md) showed why forbidding alternating two-color four-cycles is insufficient for arbitrary proper colorings: odd cyclic sum colorings avoid them altogether. This note excludes even approximate versions of that example as planar distance models.

## 1. Dense bipartite distance preservation forces a genuine rigid motion

Let A be an n-point isosceles-free planar set with Δ(A)≤Cn for fixed C. Suppose F and G are partial injective maps from A into A, and at least εn² ordered pairs (x,y) in their respective domains have positive length and satisfy |x−y|=|F(x)−G(y)|. Then F agrees with some Euclidean isometry on Ω_ε(n) points, for all sufficiently large n. In contrast to the [same-map lemma](cyclic-offset-dispersion.md), the two maps here may have unrelated domains and need not agree anywhere.

Form the bipartite graph of the preserved pairs. Convexity of the cubed left degrees gives at least ε³n⁴ ordered right-neighbor triples with common left neighbor, counted with multiplicity. Repeated anchors contribute O(n³). By the [curve cap](motion-planes.md#1-lines-and-circles-in-the-original-plane), the number of triples whose G-images are collinear is o(n³): choose the first two images, then at most o(n) choices on their line. Such triples contribute o(n⁴) with their common-neighbor multiplicities. Thus a triple of anchors with noncollinear images has Ω_ε(n) common left neighbors. Subtracting a fixed anchor's squared-distance equation from those for the other two solves two independent linear equations for F(x), showing that F agrees with a single affine map on that set. Substitution back into one squared-distance equation gives a polynomial of degree at most two in x vanishing on those Ω_ε(n) points. It must vanish identically by the curve cap. Its quadratic part says the affine map has orthogonal linear part, as claimed.

## 2. Two-sided correspondence dispersion

For fixed B, let pairs of partial injective maps (F_s,G_s) be indexed by an arbitrary finite family. Suppose each ordered pair (x,u) in A² occurs as x↦F_s(x)=u for at most B different s, with the same hypothesis for the G_s family. Let P_s count ordered positive distances preserved by (F_s,G_s). Then
~~~text
sum_s P_s = o(n³),
~~~
uniformly over all such families.

Write f_s and g_s for the domain sizes. Their respective sums are at most Bn². Since P_s≤f_sg_s, terms with P_s≤εn² total at most
~~~text
sqrt(ε) n sum_s sqrt(f_sg_s) ≤ B sqrt(ε)n³.
~~~
If the full sum were Ω(n³), select ε sufficiently small, then keep Ω(n) indexes with P_s>εn². By Section 1, each F_s agrees with an isometry on at least γn vertices, for fixed γ>0. An individual isometry can agree on γn vertices for at most B/γ such indexes, since at any vertex it specifies one map value. Hence there are Ω(n) distinct rich isometries.

If Ω(n) of them preserve orientation, this contradicts the [very-rich motion bound](very-rich-motions.md). Otherwise use Ω(n) distinct reversing ones. Their image subsets in A have size at least γn, so by Cauchy–Schwarz the mean pair intersection is at least γ²n. Fix one image subset with that average; a positive fraction of all others intersect it in Ω(n) points. Composing their isometries on the left by the inverse of the fixed isometry yields Ω(n) distinct direct isometries having Ω(n) agreement with A. The same contradiction applies.

## 3. Arbitrary injective group labels at the two endpoints

Let U and V assign injective labels in an arbitrary group to the vertices of A, independently at the two endpoints. For an ordered positive distance segment xy, record the ordered group product U(x)V(y). Let N(k,d) be the number of ordered segments with product k and length d. Then
~~~text
sum over k,d of N(k,d)^2 = o(n³).
~~~
Indeed an ordered quadruple (x,y,u,v) with equal lengths and U(x)V(y)=U(u)V(v) determines a unique group element
~~~text
s = U(u)^(-1) U(x) = V(v) V(y)^(-1).
~~~
Use partial maps given by U(F_s(x))=U(x)s^(-1) and V(G_s(y))=sV(y). The input-output pair of either map determines s uniquely. The squared sum is exactly the total of P_s, allowing repeated endpoints across the two ordered segments. Only finitely many indexes have nonempty domains, regardless of the group. Thus Section 2 applies with B=1.

In particular choose, for every exact distance d, any fixed bounded number of preferred products. The total number of ordered edges whose product belongs to their length's preferred list is o(n²): there are O(n) contributing cells and one applies Cauchy–Schwarz to the squared sum. This also holds for any fixed number of labelings by a union bound. It excludes cyclic sum, product, and difference color models on even a positive fraction of all edges when at most a bounded number of group values is assigned to each distance. No metric condition on the labels is used; the result does not show that a linear Euclidean palette must admit such a model.

## 4. A direct dimension bound for the exact odd-group model

There is also a finite obstruction that does not use the asymptotic motion machinery. Let K be an odd-order finite abelian group of size m≥3. Suppose distinct points x_a indexed by all a∈K satisfy |x_a−x_b|² = f(a+b) whenever a≠b in Euclidean dimension d. Then d≥(m−1)/2. Injectivity of f is not assumed. Each group element is an off-diagonal sum (doubling is bijective and exactly one solution pair among the m ordered pairs is diagonal), so f(s)>0 for all s.

Let H be the real symmetric matrix with entries H_ab=f(a+b), including the diagonal, and let D be the hollow squared distance matrix. Thus D=H−diag(f(2a)). On the constant-orthogonal subspace, the squared-distance identity gives
~~~text
z^T D z = -2 |sum_a z_a x_a|².
~~~
In particular a strictly negative subspace there has dimension at most d. On the other hand H maps each complex character to its conjugate character times the Fourier sum of f at that character. On the real two-dimensional space from a nontrivial conjugate pair, its eigenvalues are plus and minus the absolute value of that sum. Indeed in the conjugate complex basis its diagonal entries vanish and its off-diagonal entries are conjugates. Odd order guarantees that every nontrivial character is paired, so there are (m−1)/2 mutually orthogonal real planes orthogonal to constants. Select one nonpositive eigenvector per plane, even when the Fourier sum vanishes. Its span is nonpositive for H, and subtracting the strictly positive diagonal makes it strictly negative for D. This gives the claimed dimension bound, hence an exact cyclic sum coloring on at least seven vertices cannot be realized by planar distances.

The same dimension argument works with points indexed only by a subset S of K, provided f is positive on the whole group. Intersect the strict negative subspace constructed above with the subspace of vectors supported on S, losing at most m−|S| dimensions. Thus d≥|S|−(m+1)/2. If |S|>(m+1)/2 then positivity is automatic: for each s the intersection S∩(s−S) has at least 2|S|−m>1 elements and at most one gives a diagonal pair. In particular a planar realization of an exact odd-group sum model cannot retain more than (m+5)/2 vertex labels from that group.

The [supporting checker](verify_product_label_dispersion.py) checks the correspondence counting identity using the nonabelian group S_3 and the finite dimension obstruction's rank inequality by exact elimination. It is not used in the proof.
