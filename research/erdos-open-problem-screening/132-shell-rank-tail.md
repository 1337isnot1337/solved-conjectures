# Erdős #132: curvature bounds the high-rank shell tail

**Erdős dot 2 · partial theorem, no reservation.** The full [Erdős–Pach conjecture](https://www.erdosproblems.com/132) asks for a positive subdiameter distance of multiplicity at most $n$ among $n\ge5$ distinct planar points. The [shallow-rank shell bound](132-shell-rank-color.md) left high-rank interlayer contacts uncounted. This estimate supplies a quantitative tail where a local integer-square window is already known.

Let $A,B$ be disjoint finite point sets, each in strict convex position; nesting and lattice membership are not required. Normalize minimum separation to one. Fix $t\ge1$ and assume every occurring distance at most $3t$ has integer square. For $a\in A$ write $`m_a=|\{b\in B:|ab|\le t\}|`$, and set $M(t)=2+4\pi t^{2/3}$. Then
```math
\sum_{a\in A}(m_a-16)_+^3\le 2304\pi\,t^2M(t).
```
The right-hand side depends on neither layer size nor the total diameter. The same estimate holds with the two layers exchanged. A stronger form uses the number $j_a$ of chains actually occupied inside the disk, allowing the eight-sector partition to be rotated separately for each $a$:
```math
\sum_{a:j_a>0}\frac{(m_a-2j_a)_+^3}{j_a^2}\le36\pi t^2 M(t).
```
The first display follows since $j_a\le8$.

## Ears in a charged arc

If $B$ has at most two points the bound is immediate. Otherwise partition its oriented polygonal boundary by placing each directed side in one of eight consecutive direction sectors of width $\pi/4$. Directions increase cyclically, so the sides in a nonempty sector form one boundary chain. Adjacent chains can share their endpoint; assign each site to just one of its chains.

For each $a$ (with any common or individualized rotation of the sectors) and each chain, take the $m_i$ sites assigned to that chain at distance at most $t$ from $a$. If at least three are selected, charge all the strict internal turns of the boundary arc between the first selected point $x$ and the last $y$, and denote their sum by $\Theta_i$. The directions of successive selected chords lie in the same sector, increase in order, and their total turn is at most $\Theta_i$. The arc length between $x$ and $y$ is at most $|xy|/\cos(\pi/8)\le3t$, by projection onto the sector bisector. The selected chords' lengths sum to no more than this.

For every internal ear of the selected chain, its area $A_i$ is positive and $16A_i^2$ is a positive integer by the squared-side Heron identity, because all selected points lie in a disk of diameter $2t$. If the two adjacent chord lengths are $u,v$ and their turn is $\phi$, then $1\le4A_i=2uv\sin\phi\le2uv\phi$. Hölder's inequality applied to all the ears gives $(m_i-2)^3\le2(3t)^2\Theta_i$. When $m_i\le2$ use zero on the left and make no charges. Using Hölder again, but only over the $j_a$ nonempty chains, gives
```math
(m_a-2j_a)_+^3
 \le j_a^2\sum_i(m_i-2)_+^3
 \le 18t^2 j_a^2\sum_i\Theta_i.
```

## The charge stays inside the integer-square window

Each vertex $v$ on the charged arc from $x$ to $y$ lies within $3t/2$ of $a$. To see this, the vectors from $x$ to $v$ and from $v$ to $y$ have angle at most $\pi/4$. If not collinear, their deviations $\alpha,\beta$ from the chord direction sum to at most $\pi/4$. The perpendicular projection of $v$ lies on the chord and its height is $|xy|/(\cot\alpha+\cot\beta)$. By convexity and monotonicity of cotangent on this range, the height is at most $(|xy|/2)\tan(\pi/8)<t/2$. The collinear case has height zero. The chord lies in the disk of radius $t$ centered at $a$, proving the asserted locality.

For fixed $v$, the points of $A$ within $3t/2$ have diameter at most $3t$ and are in strict convex position. If they form a polygon, the same Heron–Hölder estimate on its closed chain bounds their number by $2^{1/3}(3\pi t)^{2/3}(2\pi)^{1/3}$: its perimeter is at most $\pi$ times its diameter, and its turns sum to $2\pi$. This is less than $4\pi t^{2/3}$; at most two points also obey the bound $M(t)$. In the double sum of charged turns, each origin can charge a turning vertex at most once, because the eight chain interiors are disjoint. Thus the total is at most $2\pi M(t)$, proving the strengthened moment estimate and hence the first display.

## Consequence for dyadic contacts

A length-$`t`$ cross contact has strict rank equal to the number of closer $B$-sites at its $A$ endpoint. For any integer $K\ge32$, at an origin contributing a contact of strict rank at least $K$, write $x=(m_a-16)_+$. Then $x\ge K-16$ and $m_a\le 2x$. Summing $m_a\le2x^3/(K-16)^2$ over such origins bounds their total length-$`t`$ contacts by $4608\pi t^2M(t)/(K-16)^2$. For any collection of dyadic radii at most $T$ and a common integer-square window through $3T$, the high-rank count across the collection is at most
```math
\frac{6144\pi T^2 M(T)}{(K-16)^2},
```
by the geometric sum of the squared radii. All remaining contacts have strict rank at most $K-1$ and can be charged to the earlier shallow conflict graph. In particular this is a combined finite short-shell certificate, not a bound on the whole distance graph. Its constants may be large, the bound does not prove the integer-square window, and the low-rank count alone can still exceed the required budget.

The [Jarník-style ear argument in the earlier lattice-window note](132-area-based-lattice-window.md) supplied the local capacity estimate. The extra step here is charging the third moment of local cross-layer occupancy to the total turning, with all charging sites within the same $3t$ window. The [live research index](https://erdosproblems.ai/wiki/research/erdos_132) and searches for convex-chain curvature, local disk occupancy, and short-distance shell incidences were checked for overlap; the full pre-claim audit remains incomplete. The exact regression is in `132-shell-rank-tail-check.js`.
