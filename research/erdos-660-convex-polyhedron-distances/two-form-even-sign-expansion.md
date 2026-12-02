# Additive expansion forced by the even-sign subgroup

Use the normalized coordinates and label $`\mathcal L(w)=(w_x^2+w_y^2,w_z^2+w_y^2)`$ of the [cross-orbit argument](two-form-cross-sign-orbits.md). Write $\Lambda$ for the distinct nonzero joint labels of $P$, and suppose $|\Lambda|=O(n)$. Let $`K=\{I,s_xs_y,s_xs_z,s_ys_z\}`$ be the subgroup of even coordinate sign changes. Suppose that about some origin there are linearly many orbits of $K$ with at least three of their four vertices in $P$. Then the missing relative odd signs determine at least
```math
\Omega\bigl(n^{5/4}/(\log(2n))^2\bigr)
```
different joint labels. In particular
```math
|3\Lambda-\Lambda|\gg \frac{n^{5/4}}{(\log(2n))^2},\qquad
\frac{|\Lambda+\Lambda|}{|\Lambda|}\gg \frac{n^{1/16}}{(\log(2n))^{1/2}}.
```
Both expansion estimates also hold with $S$ in place of $\Lambda$ for any subset $S\subseteq\Lambda$ containing all four even labels for a fixed positive fraction of the ordered pairs of positive-octant representatives used below. In particular a fixed triaxial deficit with an even-sign macroscopic subgroup cannot have a palette of bounded doubling.

## Count odd labels using only the original line occupancies

Translate the chosen origin to zero and choose one representative from each selected $K$ orbit. Omit the $O(\sqrt n)$ original vertices on the coordinate planes, since those are nonscalar layers. Keep a subset of linearly many representatives in one open octant, and change all of their coordinates to positive using a common sign matrix. This matrix preserves the forms and commutes with $K$. Let $A$ be the resulting representative set. Completing the selected orbits under $K$ adds no labels, since two subsets of three signs in a group of order four realize all four relative signs. Thus all four even labels of every pair from $A$ belong to $\Lambda$, apart from possible zero displacements. We may ignore identical representatives, which are only $O(n)$ pairs. The completion under all eight signs is contained in a union of eight sign images of the original vertex set and has at most sixteen points on each line parallel to a coordinate axis.

For each ordered pair $p,q\in A$, choose as an odd relative sign either $(+,+,-)$ or $(-,-,-)$. With both choices the second coordinate $v$ of the label is positive since the $z$ displacement is $`p_z+q_z\gt0`$. The two diagonal invariants $u-v$ differ by $`4p_xq_x\gt0`$, since $y$ cancels and the $z$ sign is fixed. Thus at least one of these odd labels has both $v\gt0$ and $u-v\ne0$. Call the chosen odd label $\ell$. Flipping its relative $x$ sign gives an even label on the horizontal line through $\ell$. Flipping its relative $y$ sign gives an even label on the diagonal $u-v=\text{constant}$ through $\ell$. Both even labels are nonzero.

Trim lines according to the original palette $\Lambda$, not the odd labels being counted. A horizontal or diagonal line is heavy if it contains more than $C\log(2n)$ points of $\Lambda$. Each family has $O(n/(C\log(2n)))$ heavy lines. The horizontal invariant $v$ is an ordinary nonzero squared distance in the $yz$ projection of the full sign completion. The diagonal invariant $u-v$ is a nonzero Minkowski squared distance in its $xz$ projection. Projection fibres are bounded by sixteen. The planar Euclidean and Minkowski distance energies are therefore $O(n^3\log(2n))$ for these pairs. Cauchy–Schwarz bounds pairs whose selected nonzero invariant hits a heavy line by $O(n^2/\sqrt C)$. Choose the fixed constant $C$ sufficiently large for the fixed positive density of the pairs under consideration. This applies also when only pairs with all four even labels in $S$ are under consideration. [Guth and Katz, Proposition 2.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n1-p02-p.pdf), [Roche-Newton and Rudnev, Proposition 4](https://arxiv.org/pdf/1203.6237).

For a surviving odd label, each of its horizontal and diagonal even companions now has only $O(\log(2n))$ choices. Their separations from it determine $`a=p_xq_x`$ and $`b=p_yq_y`$ by dividing by four in the corresponding directions. For a fixed choice of the odd sign mask, the first coordinate of the label also determines $`U=p_x^2+q_x^2+p_y^2+q_y^2`$, after adding the signed cross terms. There are just two possible masks. Thus each triple of labels confines its source projections $(x,y)$ to
```math
x^2+a^2/x^2+y^2+b^2/y^2=U.
```
This bounded-degree curve has no line or circle by the [reciprocal-square argument](two-form-cross-sign-orbits.md#one-triple-confines-its-sources-to-a-noncircular-planar-curve). Its projected Euclidean distances are first coordinates of labels already realized by the even identity sign between representatives of $A$. Hence there are at most $J$ such distances, and Pach–de Zeeuw gives $O(J^{3/4})=O(n^{3/4})$ source projections. Each has bounded fibre, and determines the target projection $(a/x,b/y)$, also with bounded fibre. A triple therefore accounts for $O(n^{3/4})$ ordered pairs. It follows that $\Omega(n^2)$ surviving pairs require $\Omega(n^{5/4}/(\log(2n))^2)$ different odd labels. [Pach and de Zeeuw, Theorem 1.1](https://arxiv.org/abs/1308.0177).

## Move the odd labels back to the original palette's sumsets

Write $`M=(p_x^2+q_x^2+p_y^2+q_y^2,p_z^2+q_z^2+p_y^2+q_y^2)`$. For every relative mask the label equals $M$ plus a signed sum of the three coordinate products times their label directions. Thus $M$ is the mean of the four even labels, and an odd label $\ell$ lies opposite the even label $\ell'$ from the mask with all three signs reversed. In particular $\ell+\ell'=2M$, so $2\ell$ is the sum of the other three even labels minus $\ell'$. The large number of odd labels thus gives the stated bound for $3\Lambda-\Lambda$ or for $3S-S$ in the restricted case. If $D=|\Lambda+\Lambda|/|\Lambda|$, Plünnecke–Ruzsa gives $|3\Lambda-\Lambda|\le D^4|\Lambda|$. Together with $|\Lambda|=O(n)$ this proves $D\gg n^{1/16}/(\log(2n))^{1/2}$. The same reasoning applies to any $S$ supporting a positive fraction of the pairs. [Petridis, *New Proofs of Plünnecke-Type Estimates for Product Sets in Groups*](https://arxiv.org/abs/1101.3507).

If the even-sign subgroup is macroscopic in the [simultaneous triangle argument](two-form-sign-compositions.md#retain-only-the-parameters-that-can-supply-cubic-triangle-counts), two of its distinct nonidentity maps have a common domain of size $\Omega(n)$. The maps are commuting involutions, and their four-element group is centred at a common fixed point. Away from the coordinate planes, each vertex in the common domain has at least three members of its four-element orbit in $P$. The odd-label expansion thus applies to that macroscopic case. It leaves open the case of an additively expanding original palette, the intermediate affine overlaps, and the unrestricted conjecture.

## Light rows, columns and diagonals alone allow quadratically many even patterns

An even label pattern with positive cross terms $`a=2p_xq_x`$, $`b=2p_yq_y`$, $`c=2p_zq_z`$ and mean $(U,V)$ has points, in the order of zero flips and the $xy,xz,yz$ flips,
```math
(U-a-b,V-b-c),\quad (U+a+b,V+b-c),\quad
(U+a-b,V-b+c),\quad (U-a+b,V+b+c).
```
Writing the four points as $`(x_j,y_j)`$, their linear constraints are
```math
\begin{split}
X&=x_1+x_2-x_3-x_4=0,
\\ Y&=y_1-y_2-y_3+y_4=0,
\\ Z&=(x_1-y_1)-(x_2-y_2)+(x_3-y_3)-(x_4-y_4)=0.
\end{split}
```
Conversely these equations define exactly the linear image of the five pattern parameters. The equations are independent, and the parameters are recovered from the coordinate average, $`(x_2-x_4)/2`$, $`(x_2-x_3)/2`$ and $`(y_4-y_2)/2`$.

For an integer $N$, start with the pattern having $a=b=c=10N$ and $U=V=100N$. At the four points put arithmetic progressions with respective direction vectors $(2,-3),(2,1),(4,-1),(4,3)$ and integer indices in $[-N,N]$. The union has $\Theta(N)$ points and at most four on any horizontal, vertical or diagonal line of slope one. For perturbations with indices $`t_1,t_2,t_3,t_4`$, the equation $2X+3Y+Z=0$ holds identically. More explicitly, for integers $r,s$ between zero and $\lfloor N/10\rfloor$, the index choice
```math
(t_1,t_2,t_3,t_4)=(s-r,5r+3s,2r,2s)
```
satisfies all three equations and stays within the allowed ranges. The cross terms remain positive and $U-b\gt a$, $V-b\gt c$. Consequently each such pattern could be obtained from some two positive vectors: take $`p_y=q_y=\sqrt{b/2}`$, then choose the two $x$ coordinates with product $a/2$ and squared sum $U-b$, and the two $z$ coordinates with product $c/2$ and squared sum $V-b$. There are $\Omega(N^2)$ distinct patterns. Thus the three light-line conditions do not give a subquadratic count of candidate even patterns without geometric information relating different pairs.

The four-progressions example is not a joint palette for a large convex-position set. In fact for any palette line not horizontal, vertical or of slope one, its equation prescribes $Q'(p-q)=d$ for a nondegenerate quadratic form $`Q'=a'Q_1+b'Q_2`$. Given three distinct pins in $P$, the difference of two such equations gives two independent linear conditions on a common target, because the pins are noncollinear and the form is nondegenerate. At most two vertices can lie on their common line. Counting triples of pins per target bounds the pairs labelled on one such palette line by $O(n^{5/3})$. A bounded number of oblique lines therefore cannot carry a positive fraction of the $n(n-1)$ pairs. A general bound combining this geometric fact with the four-label pattern count is still missing.
