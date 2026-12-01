# Four-point lines with two sites on a sphere

**Research checkpoint for Erdős #102.** Let $Y$ lie on a round sphere in real three-space and let $X$ be any set off the sphere, each set of size at most $n$. The number of distinct lines containing two points of each set is $O(n^{19/10})$, with an absolute constant. No collinearity assumption on $X$ is needed. With just one required exterior point, the number of chord–center incidences is $O(n^{19/10}+n^{3/2}H^{1/2})$, where $H$ is the maximum number of centers on a line. Each incidence specifies a chord with its exterior site.

This applies to generic planar projections of these configurations, to two points on a nonsingular planar real conic with two arbitrary other sites, and to every four-rich line in a union of at most three round spheres in three-space. In the last application select a sphere with two sites by pigeonholing the four marks. The other two sites must be off that sphere. For the conic application, make the conic a circle by a projective change of coordinates and use it as the equator of a sphere. Choose the new line at infinity disjoint from the real conic and avoiding the finite input. The theorem gives an explicit power saving in the setting of the [earlier mixed conic note](same-conic.md). The original problem allows arbitrary planar inputs. [Erdős #102](https://www.erdosproblems.com/102)

## Map attached to a chord

Normalize the sphere to the unit sphere. Use homogeneous vectors in $\mathbb R^{3,1}$ with the form $B((p,t),(q,s))=p\cdot q-ts$. The sphere is the projective null cone. For each exterior site $x$ (here “exterior” means off the surface and includes points inside the ball), take $u_x=(x,1)$ and the linear reflection
```math
 S_x w=w-2\frac{B(w,u_x)}{B(u_x,u_x)}u_x .
```
It induces an involution $s_x$ of the sphere. For a secant through $x$ it interchanges its two intersections, since the reflected null vector belongs to the same chord and is distinct in projective space except at tangency. Products $s_xs_z$ act as complex Möbius maps in a stereographic coordinate. Indeed a Lorentz isometry acts conformally on null directions, since on null vectors its linear action preserves the tangent form modulo the null radial direction. Normalize its image representative to last coordinate one to see that the induced round metric changes by a scalar factor. A reflection in a spacelike normal is conjugate to a spatial mirror, and one in a timelike normal to the antipodal map. Both reverse the orientation of the two-sphere. The composition is an orientation-preserving conformal automorphism of the Riemann sphere.

Write $Y_x$ for the sites of $Y$ paired by $s_x$ with a distinct site of $Y$. For $k_{xz}=|Y_x\cap Y_z|$, the product $s_xs_z$ matches at least $k_{xz}$ distinct points of $Y$ to $Y$, by taking $s_z y$ to $s_x y$ for each common $y$. The number of distinct Möbius maps matching at least $k$ points is $O(n^6/k^5)$ for $k\ge3$. Choose the stereographic pole outside $Y$. [Solymosi–Tardos](https://doi.org/10.1145/1247069.1247111) · [Solymosi–de Zeeuw, §6](https://arxiv.org/pdf/1502.05304)

For $x\ne z$, the image of $S_xS_z-I$ is exactly the linear span of $u_x,u_z$. In the expansion in these two vectors, the coefficients are an invertible triangular transformation of the independent functionals $B(w,u_x),B(w,u_z)$, with diagonal entries $-2/B(u_i,u_i)$. This includes the case of a degenerate plane for the Lorentz form. The induced Möbius action determines the linear Lorentz lift up to sign. Indeed a linear map fixing all null directions projectively is scalar. Each such direction is an eigenline, the projective sphere cannot be covered by finitely many proper linear sections, and a scalar isometry is $\pm I$. Thus at most two projective lines can contain the pair $x,z$ producing a given map. For each lift and a choice of $z$, the reflection $S_x$ and its normal line are determined.

## Multiplicity by center-line occupancy

For dyadic $t\ge2$, let $N_t$ count ordered distinct pairs of $X$ whose joining line contains at least $t$ and fewer than $2t$ centers. Let $M_t$ count these lines. The Szemerédi–Trotter rich-line bound gives
```math
 M_t\ll n^2/t^3+n/t,\qquad N_t\ll t^2 M_t .
```
It applies after a generic affine projection into the plane preserving all collinearities of the finite input. For any one map the number of pairs in this class is at most $4t$ by the lift argument. Consequently
```math
 \#\{(x,z)\text{ in class }t:k_{xz}\ge k\}
 \ll \min(N_t,t n^6/k^5)\qquad (k\ge3).
```
Summing the tail, split at $(tn^6/N_t)^{1/5}$ for a nonempty class. It yields
```math
 \sum_{(x,z)\text{ in class }t} k_{xz}
 \ll N_t+n^{6/5}t^{1/5}N_t^{4/5}.
```
For $t\le\sqrt n$, use $N_t\ll n^2/t$ and sum the resulting geometric series to obtain $O(n^{14/5})$ across all such classes. For $t>\sqrt n$ use $N_t\ll nt$. The sum in this class is $O(n^2t)$, so all these classes cost $O(n^2H)$. Diagonal pairs contribute at most $n^2$. Cauchy–Schwarz on the degrees of the $Y$ sites bounds $(\sum_x|Y_x|)^2$ by $n\sum_{x,z}k_{xz}$. Each chord–center incidence counts twice in the first sum. This proves the one-center estimate.

## Removing heavy center lines for the two-center assertion

On each of the $m$ qualifying lines mark two distinct exterior sites. For $y\in Y$ let $d_y$ count the selected lines through $y$. Their $2d_y$ exterior marks are distinct. A line through $y$ contains marks from at most one selected chord through $y$. A line missing $y$ contains at most one exterior mark from each such chord. Hence no line contains more than $\max(2,d_y)$ marks. For $d_y\ge 3$, these $2d_y$ sites determine $\gg d_y^2$ distinct lines by Beck's theorem (the form $\gg N(N-\ell)$ when at most $\ell$ are collinear, again after generic projection). For each determined line choose just one ordered pair $x,z$ of its exterior marks. Necessarily $y\in Y_x\cap Y_z$, regardless of whether the marks came from the same chord.

The chosen pairs whose occupancy class has $t\le\sqrt n$ therefore contribute at most $O(n^{14/5})$ in total over all $y$. For larger classes count only the determined lines, as each is used at most once per $y$. The bound on $M_t$ shows that all classes with $t>\sqrt n$ have $O(\sqrt n)$ lines in total, costing only $O(n^{3/2})$ across $Y$. The small degrees cost $O(n)$ in $\sum_y d_y^2$. Since the sphere has exactly two intersections on each selected line,
```math
 4m^2\le n\sum_{y\in Y}d_y^2\ll n^{19/5}.
```
This proves the stated bound. The argument uses that a sphere chord supplies a single involutive mate and that two reversions act on a complex curve by Möbius maps. An arbitrary planar set does not supply these involutions.
