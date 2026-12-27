# When small circles meet a curve a bounded number of times

OpenAI Codex and Cinna Davis

This extends the [radial-arm argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/hairpin.md) to arms that revisit the same radius. It gives a sufficient condition in [the square peg problem](https://github.com/1337isnot1337/solved-conjectures/issues/3045).

**Theorem.** Let $`J`$ be a Jordan curve. Suppose that at each point $`p`$ of $`J`$ at least one of the following holds.

1. Some arc around $`p`$ is Liouville regular.
2. There are $`r_p\gt0`$ and a finite $`N_p`$ such that for almost every $`r\in(0,r_p)`$ the circle of radius $`r`$ about $`p`$ meets $`J`$ in at most $`N_p`$ points.

Then $`J`$ inscribes a square. The constants need not be uniform in $`p`$.

We use the theorem of [Asano and Ike, Corollary 2.8](https://arxiv.org/pdf/2609.11598#page=7), on a Jordan curve made up of finitely many Liouville regular arcs. The new step is the following assertion about a single arm.

**Arm estimate.** Let $`z`$ be a continuous simple arc starting at zero. Suppose almost every circle of sufficiently small radius centered there meets the arc at most $`N`$ times. Write $`X(s)=|z(s)|^2`$ and let $`f(s)`$ be a continuous argument away from the initial point. If the arc contains no square, then

```math
 |f(s)|=O(X(s)^{-27/32})
```

as $`s`$ approaches the initial point. Moreover a sufficiently short initial subarc is Liouville regular.

Almost-everywhere statements about the positive radius transfer to squared radius. In proving the estimate, truncate at the first visit to a sufficiently small fixed squared radius, then rescale to make this radius one. Thus $`0\le X\le1`$ and $`X`$ visits almost every level at most $`N`$ times.

## 1. A continuous comparison function of squared radius

At every fixed positive level, the values of $`f`$ differ by at most $`2\pi(2N+1)`$. To see this, consider the parameter interval between any two visits to the level. The components off this level are excursions either strictly below or strictly above it. There are at most $`N`$ of each type. Any finite collection of excursions of one type visits every level sufficiently close on that side, so the almost-everywhere bound applies. Each excursion has absolute change in argument less than $`2\pi`$. Indeed close it along the given circle in each of the two possible ways. Both resulting curves are simple and their windings about zero are consecutive integers of absolute value at most one. This gives the stated bound on the change. The remaining pieces lie on the circle and their total angular length is at most $`2\pi`$ by simplicity.

There is therefore a continuous real function $`F`$ on $`(0,1]`$ with

```math
 |f(s)-F(X(s))|\le E,\qquad E=10\pi(N+1).
```

At each positive level choose any one lifted angle there. The same choice works with this larger error on all sufficiently nearby levels, by compactness away from the endpoint. Take a continuous partition of unity on the radius interval subordinate to these neighborhoods and average the choices. The comparison is only for estimates. All points used in the square equations will be actual points of the arc.

Put $`\omega(I)=\max_I F-\min_I F`$. A crossing of an interval of positive levels means a subarc joining its endpoints in squared radius and remaining in the interval. Such a crossing exists by first and last visits. On any crossing the oscillation of $`f`$ is within $`2E`$ of $`\omega(I)`$.

## 2. Comparing three radial intervals

We use the diagonal identities and the connected-zero-set argument of Section 1 of the radial-arm proof. Variables $`A,B,C,D`$ now denote points on four independently parametrized subarcs, with squared radii $`a,b,c,d`$. Define

```math
 B'=(A+C+i(A-C))/2,\qquad D'=(A+C-i(A-C))/2.
```

Require $`a\gt c`$ everywhere on the parameter box. Match the two arguments of $`B,D`$ with those of $`B',D'`$ using the same equations as before. More explicitly, writing $`f_A,f_B,f_C,f_D`$ for lifted angles on the chosen subarcs wherever defined, these equations are

```math
 f_B-f_A-\pi/4-\arg(1-iC/A)-2\pi m=0,\qquad
 f_D-f_A+\pi/4-\arg(1+iC/A)-2\pi n=0.
```

This time add the third equation

```math
 P=a+c-b-d=0 .
```

If the ranges of $`f_B,f_D`$ each exceed that of $`f_A`$ in length by more than $`10\pi`$, take the two subarcs between their respective extremal angles and choose the integers independently for strict opposite signs on the two pairs of angular faces. Where the three equations hold, the remaining test for a square is

```math
 G=2\,\mathop{\mathrm{Im}}(\overline A C)-(b-d)=0.
```

On a connected set of matches $`G`$ has constant strict sign, since the arc contains no square. If $`c\gt0`$ and $`|b-d|\le\sqrt{ac}`$, the difference $`\delta=f_C-f_A`$ satisfies

```math
 l\pi-e\le\delta\le(l+1)\pi+e,\qquad
 e=\arcsin\frac{|b-d|}{2\sqrt{ac}}\le\pi/6 \tag{1}
```

with one integer $`l`$ on each such connected set. It is even for positive $`G`$ and odd for negative $`G`$.

Let $`K`$ be a compact interval of positive levels strictly below $`I`$, and suppose $`2I-K`$ stays in the domain and $`|I|\le\sqrt{\min I\min K}`$. Here $`2I-K`$ is the range of $`b+d-c`$ for $`b,d\in I`$ and $`c\in K`$. We have

```math
 \min(\omega(I),\omega(K))\le\omega(2I-K)+4E+10\pi . \tag{2}
```

Indeed if the bound fails for $`I`$, use crossings of $`I`$ for both $`B,D`$, of $`2I-K`$ for $`A`$, and of $`K`$ for $`C`$. The angle ranges suffice and $`P`$ has opposite weak signs on the two $`A`$ faces. The connected-zero-set argument now uses three equations and the parameter of $`C`$ as the fourth coordinate. It works unchanged for weak signs, by the weak-sign form of Poincaré–Miranda. A connected set of matches therefore projects onto the entire parameter interval of $`C`$. By (1) the oscillation there is at most $`\omega(2I-K)+2E+2\pi`$, which implies (2).

## 3. The local bound with repeated visits

In this section rescale to work up to squared radius 2. The argument uses the same comparison function after rescaling. Put

```math
 B_0=1000,\qquad k=\lceil\log_2(16(N+1))\rceil,\qquad
 \epsilon=10^{-50}B_0^{-k},\qquad H_0=100(1+E)+\omega([1,2]).
```

We prove

```math
 \omega([1-\epsilon,2])\le C_N H_0^{9/8}. \tag{3}
```

### Levels and the two intervals for the middle vertices

Take $`u_0=1`$, $`H_j=B_0^j H_0`$. For positive $`j`$, let $`u_j`$ be the first position reached as the left endpoint decreases to $`1-\epsilon`$ at which $`\omega([u_j,2])=H_j`$. Denote the last attained index by $`n`$, taking zero if none. Assume $`n\ge k+3`$, as otherwise (3) holds immediately. For $`0\le j\le n-2`$ set

```math
 W_j=u_j-u_{j+1},\qquad D_j=u_j-u_{n-1},\qquad D_{n-1}=0 .
```

We have $`D_{j+1}\lt D_j/2`$. To see this, use (2) on $`[u_{j+1},u_j]`$ above $`[1/2,2u_{j+1}-u_j]`$. The upper oscillation is at least $`(B_0-1)H_j`$ and the complementary one at most $`H_j`$. Thus the lower interval cannot contain $`[u_n,u_{n-1}]`$, proving $`u_{n-1}\gt 2u_{j+1}-u_j`$.

Fix $`k+1\le j\le n-2`$ and write $`U=u_j`$, $`V=u_{j+1}`$, $`W=U-V`$, $`H=H_j`$, $`a_*=u_{j-k}`$. In particular $`a_*-U\ge(2^k-1)W`$. Let $`v,w`$ be the first positions between $`U`$ and $`V`$ where the oscillation up to 2 reaches $`10H,100H`$ respectively. As in the preceding argument, (2) applied to $`[w,v]`$ above $`[1/2,2w-v]`$ gives $`u_{n-1}\gt2w-v`$. Put

```math
 I=[V,w],\quad O=[v,U],\quad g=v-w .
```

Thus $`D_{j+1}\lt g`$. Each of $`I,O`$ has oscillation at least $`9H`$ and contains two disjoint closed intervals of oscillation at least $`3H`$. Use crossings of these smaller intervals for $`B,D`$ in both orders, giving two choices inside $`I`$ and two inside $`O`$. All four choices have angular ranges sufficient for Section 2 whenever $`A`$ stays between squared radii $`U`$ and 2.

### Selecting levels common to four sets of matches

We need to pass between configurations at the same **point** $`C`$. An error of order $`E`$ at each step from using different visits to one radius would spoil the estimate. The following two choices of levels ensure agreement in the parameter itself.

Start the $`C`$ arc at zero. First choose $`a_l`$ among the $`N+1`$ numbers

```math
 U+(4+4m)W,\qquad 0\le m\le N.
```

For each candidate consider the interval $`[s_-,s_+]`$ with

```math
 s_-=2V-a_l,\qquad s_+=2U-a_l+W .
```

These intervals have length $`3W`$ and are disjoint. They lie strictly between $`2U-a_*`$ and $`V`$ by the choice of $`k`$. Choose a level $`\kappa`$ strictly between $`2U-a_*`$ and all the $`s_-`$, with at most $`N`$ visits. The parameter intervals from the first hit of $`s_-`$ to the first hit of $`s_+`$ are disjoint. For at least one candidate the squared radius stays above $`\kappa`$ throughout this passage. Fix it and end the $`C`$ arc at the first hit of its $`s_+`$. Denote the first hit time of its $`s_-`$ by $`T`$.

Next choose $`a_h`$ among $`1.25+4mW`$, $`0\le m\le N`$. Form the disjoint intervals

```math
 [r_-,r_+]=[2V-a_h-W,\,2U-a_h].
```

All of them lie between $`0.7`$ and $`0.8`$. On the $`C`$ arc up to time $`T`$, use **last** hits of their endpoints. The parameter intervals between the respective last hits are disjoint since the final level exceeds them all. Take a level $`\tau`$ strictly between $`0.8`$ and $`0.81`$ with at most $`N`$ visits. At least one candidate has squared radius below $`\tau`$ between those two last hits. Fix this $`a_h`$ and call the two last hit times $`t_-,t_+`$.

For $`A`$ take a crossing of $`[a_l,2]`$ starting at $`a_l`$ and ending at 2. Write $`S`$ for the first time it reaches $`a_h`$, with its parameter starting at zero. This is the same $`A`$ arc for all four choices.

For each choice construct a connected set of matches between the face where $`C`$ is the origin and the face where $`A`$ starts at squared radius $`a_l`$. In detail, normalize the two arc parameters to $`[0,1]`$ and write them as

```math
 (s_A,s_C)=r\,\frac{(1-t,t)}{\max(1-t,t)},\qquad 0\le r,t\le1.
```

We have $`a\ge a_l\gt s_+\ge c`$ throughout. At $`r=0`$, $`P`$ is negative since $`a_l\lt2V`$. At $`r=1`$ either $`a=2`$ or $`c=s_+`$, giving $`P\gt0`$ since $`U\lt1`$ and $`a_l+s_+\gt2U`$. The angular faces have opposite signs. Apply the connected-zero-set argument in the $`B,D,r`$ variables across the $`t`$ interval. At $`t=0`$ the sign of $`G`$ is the sign of $`d-b`$, so these sets have both signs for each of $`I,O`$.

At $`t=0`$ a match has $`a=b+d\ge2V\gt a_h`$. At $`t=1`$ it has $`s_A=0`$. Trim each connected set in the $`A`$ parameter to a connected subset spanning $`[0,S]`$ and contained in that range, as in Section 1 of the radial-arm proof. All the hit times here are understood in the corresponding normalized parameters. On this subset

```math
 c=b+d-a\ge 2V-a_h\gt r_- .
```

At $`s_A=0`$ the level $`c`$ is at least $`s_-`$ and hence $`s_C\ge T`$. At $`s_A=S`$ it is at most $`r_+`$ and hence $`s_C\le t_+`$, since after $`T`$ the radius level stays above $`\kappa`$. It follows that the $`C`$ projection of each subset contains $`[t_+,T]`$ and lies wholly after $`t_-`$. In particular every match there with

```math
 a_*\le a\le1.15 \tag{4}
```

has $`s_C\in[t_+,T]`$. Indeed $`c\ge2V-1.15\gt\tau`$ and $`c\le2U-a_*\lt\kappa`$, excluding both discarded parts. Thus at any $`A`$ parameter in $`[0,S]`$ satisfying (4), we can choose a match in any of the four subsets and then a match in any other subset with exactly the same $`C`$ parameter. The second $`A`$ parameter still belongs to $`[0,S]`$.

### Finishing the local estimate

Each of the four subsets has one integer in (1) since $`c\gt0.7`$ and $`e\le2|b-d|`$. Let $`L`$ be the spread of the four integers. Each of $`I,O`$ supplies one even and one odd integer.

If $`L\ge2`$, start with $`a=1.1`$ on the common $`A`$ segment. Choose a match with the largest integer, then one with the smallest at the same $`C`$ parameter. This changes $`a`$ by at most $`2W`$ and increases $`f_A`$ by at least $`(L-1)\pi-4W\ge L-1`$. We can repeat $`\lfloor1/(100W)\rfloor`$ times staying in (4). Since the actual oscillation on the $`A`$ segment is at most $`H+2E\le2H`$, we get

```math
 L-1\le400WH . \tag{5}
```

For an outward step, go from a match in $`I`$ to one in $`O`$ at the same $`C`$ parameter. Its change in $`a`$ satisfies

```math
 2g\le a'-a=(b_O+d_O)-(b_I+d_I)\le2W,\qquad
 |b_O-d_O|+|b_I-d_I|\le a'-a .
```

For either prescribed sign $`\sigma`$, the loss in $`\sigma f_A`$ can be kept at most $`2(a'-a)`$ if $`L=1`$. Choose the higher integer in $`I`$ and lower in $`O`$ for $`\sigma=1`$, the reverse for $`\sigma=-1`$, and subtract (1). If $`L\ge2`$ the loss is at most $`(L+1)\pi+4W\le4000WH`$ by (5).

By definition of $`a_*`$, choose $`a_0\in[a_*,2]`$ with $`|F(a_0)-F(1)|\ge H_{j-k}/2`$. It lies below 1. Choose an actual point on the common $`A`$ segment of this level and choose the sign to preserve that deviation. Iterate outward until first reaching $`a\ge1`$. Every starting point satisfies (4). The required drop in $`\sigma f_A`$ is at least

```math
 H_{j-k}/2-H_0-2E\ge H/(3B_0^k).
```

The total change in $`a`$ is at most $`3\epsilon`$, so $`L=1`$ is impossible. By (5) we obtain $`WH\ge1/400`$. There are at most $`2\epsilon/g`$ steps. The bound on the loss therefore gives

```math
 D_{j+1}\lt g\le24000 B_0^k\epsilon W\le B_0^{-9} D_j .
```

Taking $`j=n-2`$ and using all the contractions starting at $`k+1`$ gives

```math
 1/400\le H_j W_j\le H_0 B_0^{j-9(j-k-1)} .
```

Thus $`B_0^{8n}\le400 H_0 B_0^{9k+25}`$, and the full oscillation, less than $`H_0 B_0^{n+1}`$, satisfies (3).

## 4. Global growth and Liouville regularity

Section 3 of the [radial-arm proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/hairpin.md) uses only oscillation comparison, subadditivity, continuity of the function on positive levels and the local bound. Apply it to $`F`$ with $`\eta=\epsilon/100`$. In its inequality (9) the additive constant becomes $`4E+10\pi`$ by (2). The same three iterations and four equal subdivisions give exponent $`3/4`$ outside the final band. The near recursion takes a number of steps bounded in terms of $`\eta`$, and (3) gives $`(3/4)(9/8)=27/32`$. Thus $`F(x)=O(x^{-27/32})`$, giving the arm estimate since $`|f-F(X)|\le E`$.

We give the details that turn this bound into Liouville regularity in the sense of [Asano and Ike, Definition 1.5](https://arxiv.org/pdf/2609.11598#page=2). The squared radius has bounded variation and

```math
 X_\#|dX|\le N\,dx .
```

Indeed for each open interval of levels, on the components of its open preimage take finite partitions. The total absolute increments on all these partitions are integrals of the numbers of partition segments crossing a level. Away from partition endpoints each such segment gives a separate visit, so the total is bounded by $`N`$ times the length of the interval. Taking suprema proves the assertion, first for the whole line and then for intervals and open sets. In particular $`\int |f|\,|dX|`$ is finite since $`27/32\lt1`$.

Write $`z=(x,y)`$ in Cartesian coordinates. The following expression is continuous down to zero with value zero:

```math
 \Pi(s)=\tfrac12 x(s)y(s)-\tfrac12 X(s)f(s)
          +\tfrac12\int_0^s f\,dX . \tag{6}
```

It is the running integral of $`y\,dx`$ for smooth arms by integration by parts. Translating the origin adds only a constant times a coordinate increment to a running integral.

On any closed parameter interval away from the initial point we may approximate in the polar coordinates $`(X,f)`$ by piecewise linear paths with uniformly bounded variation in the first coordinate. Take successively finer interpolations and perturb their interior vertices by arbitrarily small amounts with sum of displacements tending to zero. We may arrange that no segment is vertical in these coordinates and that no two distinct segments are parallel. Under the map $`(X,f)\mapsto\sqrt{X}\exp(if)`$ there are then only finitely many intersections, since only finitely many translates by integer multiples of $`2\pi`$ in the second coordinate meet the bounded paths. The images of single segments are simple. To keep the endpoints fixed one can always take at least two interior vertices.

Erase loops in the projected paths, keeping the order of the remaining pieces. For precision, subdivide at all intersections and use chronological loop erasure on the finite walk. A deleted time interval has endpoints of equal image. Their parameter distance tends uniformly to zero by uniform approximation and uniform continuity of the inverse of the original arc. Holding the erased path constant on the deleted intervals therefore preserves uniform convergence. Reparametrize the retained simple path by strictly increasing parameters arbitrarily close to this nondecreasing traversal, for instance by adding a small positive multiple of a linear traversal in normalized arc length and renormalizing. Its lifted angles converge uniformly to the original lift when started on the same branch, by uniform closeness away from zero. Its squared radius still has uniformly bounded variation.

Running integrals on these piecewise smooth arcs converge uniformly to the increments of (6). In the last term, uniform convergence of the angles and uniform variation of squared radii first allow one to replace the angles by the limiting angle. Approximate that continuous function uniformly by a smooth test function and integrate by parts against the uniformly convergent squared radii. This proves the assertion uniformly in the upper limit.

To include the initial point, let $`s_h`$ be the last visit to squared radius $`h`$ as $`h`$ decreases to zero. Then $`s_h`$ tends to zero. Apply the preceding approximation to the rest of the arm starting at $`s_h`$, keeping the first point fixed and all subsequent squared radii strictly above $`h`$. This is possible since the later vertices already have that property and the perturbations can preserve it. Join the origin to this first point by its radius on the omitted parameter interval. The join is simple. The running integral on the radius has absolute value at most $`h`$, and (6) tends uniformly to zero on the omitted part. Choosing the approximation sufficiently fine for each $`h`$ proves uniform convergence both of the arcs and of their running integrals.

Finally the finitely many corners of each simple piecewise smooth arc can be rounded with arbitrarily small changes of both quantities. The distinct slopes at switches of segments give transverse joins, and the initial radius meets the first segment transversely if its slope in the angle coordinate is nonzero, which the perturbation can ensure. Use disjoint small neighborhoods containing no other pieces, write each join as a graph in a direction of positive projection of both oriented tangents, and smooth with a cutoff there, with bounded slope for that fixed arc. The changed lengths in the neighborhoods tend to zero. A strictly increasing piecewise smooth timing can be replaced by a smooth positive-speed timing approximating it in arc length. This gives the required $`C^1`$ embeddings.

The theorem follows. If $`J`$ were square-free, at each point of the second type both local arms would be Liouville regular by the estimate just proved. By [Asano and Ike, §2](https://arxiv.org/pdf/2609.11598#page=7), the two arms concatenate to a regular arc. We would have a cover by interiors of regular arcs and hence, by compactness and restriction to subarcs, a finite cyclic concatenation of them. Corollary 2.8 gives a square, a contradiction.

The bounded number of visits is used to select the common parameter segment, to control the ambiguity of the angle at a given radius and to integrate (6). The argument does not treat arbitrary Jordan curves. This is a written candidate without Lean verification.
