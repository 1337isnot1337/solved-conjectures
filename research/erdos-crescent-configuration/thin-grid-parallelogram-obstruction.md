# Exact four-point constraints exclude thin circular and linear grids

Partial result for [Erdős #217](https://www.erdosproblems.com/217), [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). No Fourier, continuity, or other hypothesis on the residual displacements is needed. All little-oh terms below refer to a putative sequence of general-position crescents of size $`n\to\infty`$. A color of rank $`j`$ is a distance with exactly $`j`$ unordered occurrences. Removing $`o(n)`$ points reduces every rank by at most $`3o(n)`$, uniformly: each point has at most three neighbors of any fixed distance, by no four concyclic points.

## A four-point identity

Suppose four distinct points $`A,B,C,D`$ in general position satisfy $`AB=CD`$ and $`AC=BD`$. Put $`A=(-1,0)`$, $`D=(1,0)`$ after a similarity. Subtraction of the squared-distance equalities gives $`x_C=-x_B`$, and substitution gives $`y_C^2=y_B^2`$. The branch $`y_C=y_B`$ gives a reflection in the perpendicular bisector of $`AD`$; the circle through $`A,D,B`$ is invariant under that reflection and contains $`C`$. In general position this is impossible. The other branch gives
```math
B+C=A+D .
```
In particular, if $`A,B,C,D`$ have this cyclic order on their convex hull, both branches are impossible: in the second branch the disjoint boundary edges $`AD,BC`$ would have the same midpoint. The equal-sided and equal-diagonal cyclic obstruction is classical and already used in [Classification of Crescent Configurations, §3](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/CrescentConfig010919.pdf#page=7).

## Circular grid, with as many as $`(4/3-\eta)n`$ labels

**Claim.** For any fixed $`\eta>0`$, a crescent sequence cannot, after similarities and deletion of $`o(n)`$ exceptions, be embedded at maximum displacement $`o(1/N)`$ from distinct vertices of a nominal regular $`N`$-gon with $`N\le (4/3-\eta)n`$. In particular this excludes the entire nearly full thin angular-grid regime, including arbitrary fast oscillations.

Index the grid by $`\mathbb Z/N\mathbb Z`$. A step $`k`$, $`1\le k<N/2`$, has at most $`N`$ retained edges, each of a unique form $`\{i,i+k\}`$. Its nominal length is $`2\sin(\pi k/N)`$. There are only $`o(N)`$ nonisolated step bands: the nominal length gaps on any fixed compact subinterval of $`(0,1/2)`$ are $`\gg 1/N`$ by differentiation, and a slowly vanishing endpoint cutoff makes these gaps dominate the uniform $`o(1/N)`$ errors. Monotonicity orders all nominal bands, including the endpoint bands. The potential half-turn step also has at most $`N`$ edges. Thus the nonisolated and half-turn bands together have $`o(n^2)`$ retained edges.

Set $`C_0=4/3-\eta`$; the assumptions are already impossible asymptotically if $`C_0<1`$. Choose $`3C_0/4<q<1`$. There are $`(1-q)n+O(1)`$ original colors of rank at least $`qn`$; they retain at least $`qn-o(n)>3N/4`$ occurrences each, with a positive linear margin. All but $`o(n)`$ of these colors occur in an isolated step, since otherwise they would use disjoint batches of $`\gg n`$ retained edges in the $`o(n^2)`$ exceptional reservoir. A color meeting an isolated step has all its retained edges there. Each such step carries at most one of these colors, because two colors of more than $`3N/4`$ occurrences cannot fit into $`N`$ edges. This supplies linearly many distinct high-color steps. Choose two of them $`k<l`$ so that $`k/N,\,(l-k)/N,\,(N-k-l)/N`$ are bounded below by a common positive constant. For example, first discard at most $`2\delta N+O(1)`$ steps within $`\delta N`$ of $`0`$ or $`N/2`$ for a sufficiently small fixed $`\delta>0`$, then choose the first and last of the remaining steps.

Let $`E_k`$ and $`E_l`$ be the start sets of the selected high color in the two bands. The four sets
```math
 E_k,\quad E_k-l,\quad E_l,\quad E_l-k
```
each have more than $`3N/4`$ elements, so they have a common index $`i`$ by the union bound on their complements. All four vertices $`A=z_i,B=z_{i+k},C=z_{i+l},D=z_{i+k+l}`$ exist and obey $`AB=CD`$ and $`AC=BD`$. Their nominal angles in this cyclic order have consecutive gaps uniformly bounded below. On the unit circle every ordered triple of these four has positive signed area, bounded away from zero by compactness of the separated angle set. The uniform displacement tends to zero, so those signs persist. Thus the actual quadrilateral has convex boundary order $`A,B,C,D`$, contradicting the four-point identity.

The argument only uses ranks at least $`qn`$ and isolated distances; it does not require the two-color theorem. The coefficient $`4/3`$ reflects the simple four-set overlap bound, not a claim of sharpness.

## Path grids around a line or a fixed arc of length at most a semicircle

**Claim.** There is no sequence with all but $`o(n)`$ points at maximum displacement $`o(1/N)`$ from distinct labels of a nominal grid of $`N`$ equally spaced points along a unit segment, with $`N/n\to1`$. The same holds for $`N`$ equally spaced angles on any fixed positive-length arc of the unit circle of angular span at most $`\pi`$. Unlike the circular argument, the proof does not use convexity.

Index labels $`0,\ldots,N-1`$. The nominal length of step $`k`$ is $`k/(N-1)`$ for the segment and $`2\sin(\theta k/(2(N-1)))`$ for an arc of angular span $`\theta`$. These are strictly increasing in $`k`$, and on fixed interior fractions consecutive lengths differ by $`\gg 1/N`$. As with the circular grid, all but $`o(n)`$ steps are isolated. At most $`2d`$ edges are missing in any step, where $`d=o(n)`$ is the number of unoccupied labels, so only the last $`2d`$ steps can be empty. There are $`n-o(n)`$ nonempty isolated steps, each consuming at least one different color out of $`n-1`$. Therefore all but $`o(n)`$ steps are nonempty, isolated, monochromatic bands.

Choose an integer $`k\in[N/20,N/10]`$ such that both $`k,2k`$ are among these monochromatic steps: each bad step bans at most two candidates. Choose $`i`$ with $`0\le i\le N-1-4k`$ and all five labels $`i,i+k,\ldots,i+4k`$ occupied; at most $`5d=o(n)`$ choices of $`i`$ are excluded, while $`N-4k\ge 3N/5`$. Write $`P_a=z_{i+ak}`$ for $`a=0,\ldots,4`$. For $`a=0,1`$, the quartet $`(A,B,C,D)=(P_a,P_{a+1},P_{a+2},P_{a+3})`$ satisfies the two equalities by monochromaticity of steps $`k`$ and $`2k`$. The four-point identity gives, in turn,
```math
P_0+P_3=P_1+P_2,\qquad P_1+P_4=P_2+P_3.
```
Adding gives $`P_0+P_4=2P_2`$. These are three distinct collinear points, impossible in general position.

## Scope

This supersedes the profile-dependent exclusions for a nearly full thin regular angular grid, and also excludes thin nearly full path grids about a line or short circular arc. It does not convert the weak-limit conclusions about a line or circle into $`o(1/N)`$ microscopic grid alignment. The actual planar crescent conjecture remains unresolved.
