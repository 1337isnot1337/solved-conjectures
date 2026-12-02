# Periodic microstructure and a phase-locking obstruction on mixed rims

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Extends the [constant-length run argument](crystalline-interior-finite-length-rims.md) to rapid periodic mixing, and explains why a finite length alphabet alone does not imply the equidistribution that proof uses.

**Theorem.** Fix a finite nonempty set $`A\subset[1,\infty)`$ and a positive integer $`p`$. Take a sufficiently large exact diameter minimizer $`X`$ with diameter $`D`$, and fix any unit triangular lattice pose $`\Lambda`$. Write its cyclic hull side lengths as $`\ell_j`$, and choose any cyclic labels $`a_j\in A`$. Set
```math
 E=\sum_j|\ell_j-a_j|,\qquad H_p=\#\{j:a_{j+p}\ne a_j\}.
```
Let $`b`$ be the number of off-lattice points of $`X`$ other than true hull vertices. Then $`b+E+H_p\gg_{A,p}D`$. Thus, for example, a crystalline interior and alternating hull sides of nominal lengths $`a,b`$ are incompatible with exact optimality, even if the alternation changes on a sublinear number of edges. No assumption of finite multiplicity is needed.

## Phase cancellation on residue classes

Assume $`b+E+H_p=o(D)`$ along a sequence. Use the previous near-disk geometry: $`K=\mathop{\mathrm{conv}}X`$ lies between centered disks of radii $`D/2\pm O(\sqrt D)`$; hull tangents make angle $`O(D^{-1/4})`$ with the radial quarter-turn; arclength advances at least $`c/D`$ in radial angle per unit length. The number $`m`$ of hull vertices is $`\asymp_A D`$ since their perimeter is $`\sim\pi D`$ and differs from $`\sum a_j`$ by at most $`E`$. Rotate coordinates to fix the lattice directions.

Write $`v_{j+1}-v_j=\ell_j t_j`$ for the side in the counterclockwise direction. Unwrap the vertex indices in one turn; omit the $`O(p)`$ last transitions that would wrap the turn. On a fixed residue class modulo $`p`$, use the approximate increment
```math
 k\cdot(v_{j+p}-v_j)=s_j\, k\cdot t_j + R_j,\qquad s_j=\sum_{d=0}^{p-1}a_{j+d}
```
for a fixed nonzero reciprocal vector $`k`$. Across all $`j`$, $`\sum |R_j|=O_{A,p,k}(1+E)=o(D)`$. Indeed the length errors count at most $`p`$ times, and replacing all $`t_{j+d}`$ by $`t_j`$ costs at most $`\max A`$ times the sum of their differences; over one turn the tangent directions have total variation $`2\pi`$, and each angle jump is counted at most $`p^2`$ times. The block totals $`s_j`$ range over a fixed finite set; the total number of changes of $`s_j`$ between successive indices of their residue class is at most $`pH_p`$, since a changed block total implies at least one mismatched label in the corresponding $`p`$-step comparisons. The adjacent label pair $`(a_{j-1},a_j)`$ changes on those classes at most $`2H_p`$ times.

For any fixed adjacent label pair $`(a,b)`$ and radial angle interval $`I`$, we have
```math
 \sum_{\{j:(a_{j-1},a_j)=(a,b),\;\arg v_j\in I\}}
                                         \exp(2\pi i k\cdot v_j)=o(D).
```
To see this, discard all $`j`$ for which the nominal increment $`s_j k\cdot t_j`$ is within $`\eta`$ of an integer. Their number is $`D\,o_{\eta\downarrow0}(1)+o(D)`$: for each of the finitely many possible block totals the relevant tangent arcs have measure tending to zero, and the near-disk arc-length bound together with $`\ell_j\ge1`$ controls the number of sides. On every residue class the remaining portion of the sum breaks into $`O_{A,p,k}(1+H_p)`$ runs in which $`s_j`$ and the adjacent pair are fixed, and the nominal increment is monotone and remains within a single gap between the deleted integer neighborhoods. This uses monotonicity of the tangent angle and of the radial angle on a turn. Summing the discrete first-difference identity on each run gives $`O(1/\eta)`$ per run plus $`O(\sum |R_j|/\eta)`$ overall. In detail, the reciprocal of $`\exp(2\pi i s_j k\cdot t_j)-1`$ has total variation $`O(1/\eta)`$ on a run by its cotangent formula, and the discrepancy between the nominal and actual exponential increments is at most $`2\pi |R_j|`$. Divide by $`D`$, then send $`\eta`$ to zero. Summing over the $`p`$ residue classes proves the claim; any lattice translation multiplies the sum by a constant of modulus one.

## Asymmetric forbidden caps

This phase statement is enough even if *every* adjacent pair of side lengths differs. In the [earlier cap proof](crystalline-interior-finite-length-rims.md), replace the symmetric cap by
```math
 S(a,b)=\{(u,d):-a/2+\epsilon\lt u\lt b/2-\epsilon,\quad
                   d>\epsilon,\quad u^2+d^2<(1-\epsilon)^2\}.
```
At $`v_j`$ use $`(a,b)=(a_{j-1},a_j)`$, with $`u`$ in the counterclockwise tangent to its radial ray and $`d`$ radially inward. At every retained $`v_j`$, both actual adjacent side lengths differ from their labels by at most $`\epsilon/2`$; only $`O(E/\epsilon)=o(D)`$ vertices fail this test. For fixed small $`\epsilon`$ all the shapes $`S(a,b)`$ contain $`S(1,1)`$ and thus have area $`\ge q+2\gamma`$, for $`q=\sqrt3/2`$ and some $`\gamma>0`$. The limiting area of $`S(1,1)`$ as $`\epsilon\downarrow0`$ is $`2\int_0^{1/2}\sqrt{1-u^2}\,du>q`$. The same supporting-normal argument as before puts each cap strictly in $`K`$; it lies at distance less than one from its own $`v_j`$ and excludes every site of $`X`$.

For disjointness, an overlap would force the two vertices to be within distance two, so their short radial arc has length $`O(1)`$, and the arc length equals their tangentially projected distance up to $`o(1)`$, by the almost-alignment of all its tangents. Orient this short arc from $`v_i`$ to $`v_j`$ counterclockwise. An overlap bounds the positive projection of $`v_j-v_i`$ by
$`(a_i+a_{j-1})/2-2\epsilon+o(1)`$, using the forward half-width of the first cap and the backward half-width of the second. If the vertices are consecutive, their shared side has nominal label $`a_i=a_{j-1}`$ and actual length at least this label minus $`\epsilon/2`$. Otherwise the arc includes the first side of nominal length $`a_i`$ and the distinct last side of nominal length $`a_{j-1}`$, giving length at least $`a_i+a_{j-1}-\epsilon`$. In both cases the overlap bound is impossible.

For each fixed adjacent pair of labels and a fixed sufficiently narrow radial-angle interval, tighten the corresponding cap slightly and use its midpoint orientation to obtain a common fixed translate shape of area at least $`q+\gamma`$. The phase result averages each fixed shape's lattice count to its area divided by $`q`$, with total error $`o(D)`$, by approximation of its periodization by trigonometric polynomials. There are only finitely many shapes and intervals, and the caps are disjoint. Hence at least $`(1+\gamma/q)m+o(D)`$ distinct lattice sites in $`K`$ are forbidden. The [near-disk discrepancy lemma](crystalline-interior-unit-rim-obstruction.md) gives $`\#(\Lambda\cap K)=|K|/q+o(D)`$. Therefore
```math
 n\le m+b+|K|/q-(1+\gamma/q)m+o(D)
   \le \pi(D/2)^2/q-(\gamma/q)m+o(D).
```
Averaging lattice translations over disks of radii tending to $`D/2`$ from below, exact optimality gives $`n-1\ge\pi(D/2)^2/q`$, a contradiction. This proves the theorem.

## A two-length phase-locked sequence (not an optimizer)

One cannot simply discard the condition $`H_p=o(D)`$ and use the same Weyl argument, even for cyclic convex rims converging extremely closely to a round disk. On the circle of radius $`R`$, choose a fixed angular interval of positive length where the counterclockwise tangent $`t`$ satisfies $`0.91<k\cdot t<0.93`$, with $`k=(0,2/\sqrt3)`$, a shortest reciprocal vector of the usual triangular lattice. This interval exists because $`|k|>1`$. Position the circle so that the initial vertex has integral $`k`$-projection. Advance by consecutive chords of length either $`1`$ or $`6/5`$. The projected chord equals its length times the projected tangent at the middle of its arc. For sufficiently large $`R`$, stay in the indicated interval (use a slightly smaller compact subinterval for the actual process). The phase increment minus one lies in $`(-.09,-.07)`$ for length $`1`$ and in $`(.092,.116)`$ for length $`6/5`$.

Starting with real residual phase zero, take a unit chord whenever the residual is nonnegative, and a $`6/5`$ chord whenever it is negative; subtract one from the projected phase increment each time. The residual stays in $`[-.09,.116]`$ by induction, and there are $`\Theta(R)`$ vertices before leaving the interval because all steps have bounded lengths and angle comparable to $`1/R`$. The real part of the corresponding Fourier sum on this interval is at least $`\cos(2\pi\cdot.116)`$ times the number of vertices. Hence local equidistribution fails. Complete the complementary arc with unit chord steps and, if needed, one final longer chord: divide its angle by the unit chord angle, take the floor, and add the residual angle to one of those steps. That step has length at most two. All cyclic gaps are at least the unit chord angle, so distinct vertices are pairwise unit separated. All gaps are $`O(1/R)`$, so the inscribed convex polygon differs radially from its disk by $`O(1/R)`$. The complementary arc has Fourier sum $`o(R)`$ by the constant-length proof (just one exceptional side), so even the full rim fails the Fourier criterion. Its length error for the two-letter alphabet is $`O(1)`$.

This is only a geometric example disproving automatic phase cancellation; it is not an optimizer and does not disprove the conjecture. To handle general heterogeneous crystalline rims, one would need to exclude such phase-locking using optimality, or count forbidden lattice sites without a uniform phase law.
