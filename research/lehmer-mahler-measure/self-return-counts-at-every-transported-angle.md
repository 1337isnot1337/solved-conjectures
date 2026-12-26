# Transferring every angle of the marked perpendicular count to self-returns

Take a discrete group of real hyperbolic isometries and a finite family of closed geometric records whose axis lifts are mutually ultraparallel when distinct. Every axis carries a pure translation in either direction of length $`L>0`$. Count ordered pairs of distinct lifts modulo the group with reciprocal full common-stabilizer weight, including finite reversals. Write $`N(H)`$ for this count up to distance cosine $`H`$, and $`N_{\mathrm{self}}(H)`$ for pairs from the same geometric record. Use subscripts $`\perp,\ne\perp`$ for the angle between the transported tangent lines and $`1`$ for parallel tangent lines. All transfers below hold after fixing the record of the second source lift. These conventions agree with the [marked perpendicular count](common-perpendiculars-and-normal-directions.md) and the [parallel-tangent transfer](transferring-parallel-perpendiculars-to-self-returns.md).

Given $`j\ge1`$, orient a source axis $`A`$, let $`g`$ be its corresponding pure translation of length $`jL`$, and put $`B_i=g^i B`$. All $`B_i`$ are distinct lifts of the same record, since a nonzero power of a pure translation preserves only its own geodesic. For $`\Delta=d(A,B)`$ and $`\cosh\Delta\le H`$ the cosine of the output distance $`u=d(B_0,B_1)`$ is bounded by
```math
      U_j=1+2\sinh^2(jL/2)H^2 .
```
Indeed the foot $`x`$ on $`B`$ of the source perpendicular satisfies $`\cosh d(x,gx)=1+2\sinh^2(jL/2)\cosh^2\Delta`$, by applying the Lorentz boost in the plane of $`A`$. The pair distance is at most this displacement.

## Recovering the subspace from two or three lines

Let $`U`$ be the Lorentz two-plane of $`A`$, $`W_i`$ that of $`B_i`$, and $`p_U`$ orthogonal projection. Purity says $`g`$ fixes $`U^\perp`$ pointwise and $`g-1`$ is invertible on $`U`$. In the foot-and-tangent bases on both axes the cross pairing is diagonal, with entries $`-\cosh\Delta`$ and a signed cosine of the transported angle. Thus $`p_UW_0`$ has rank two except at a right angle, and it always contains a timelike vector. Define $`S=W_0+U`$, of Lorentz dimension three or four. At nonorthogonal angles $`W_0+W_1=S`$, since $`(g-1)W_0=(g-1)p_UW_0=U`$. At every angle,
```math
        W_0+W_1+W_2
        =W_0+(g-1)p_UW_0+(g-1)^2p_UW_0=S.                              \tag{AT1}
```
If the projection is a timelike line, its image under $`g-1`$ and the image under $`(g-1)^2`$ are independent: dependence would make the original line an eigenline of the boost, and both boost eigenlines are null.

For any fixed ordered output triple and any powers under consideration, compare two candidates $`g,g'`$. Both fix $`S^\perp`$ pointwise. Their quotient $`g^{-1}g'`$ preserves each of $`B_0,B_1`$, hence fixes their two perpendicular feet and the timelike plane they span pointwise. On the orthogonal complement of that plane in $`S`$ it is an orientation-preserving orthogonal transformation preserving the tangent line of $`B_0`$ at the foot. This positive space has dimension at most two. Its proper orthogonal group contains at most two elements preserving a line. Each possible isometry determines its oriented axis, and its translation length determines $`j`$. There are therefore at most two oriented sources over the triple, even across all powers.

Let $`T_{\mathrm{self}}(R)`$ count ordered triples of pairwise distinct lifts of one record meeting a common closed ball of radius $`R`$, with reciprocal triple-stabilizer weight. The count is finite. Fix its middle lift, translate an intersection point on it into a compact period segment, and every other lift then meets the $`2R`$-neighborhood of that segment. Translates of the finitely many compact fundamental axis segments meeting this compact set are locally finite by proper discontinuity. For $`1\le j\le J`$, a suitable ball center is the foot on $`A`$ of $`B_1`$. Its distance to the chosen foot on $`B_1`$ is $`\Delta`$, and its distance to the translated feet on the outer two lifts has cosine $`\cosh\Delta\cosh(jL)`$ by the right-triangle formula. Hence
```math
        T_{\mathrm{self}}\bigl(\mathop{\mathrm{arcosh}}(H\cosh(JL))\bigr)
                 \ \ge\ J N(H).                                         \tag{AT2}
```
Indeed introducing both orientations doubles the weighted source mass. An equivariant fiber over a representative $`y`$ contributes its cardinality divided by $`|\Gamma_y|`$ to the total mass. The fiber bound two proves (AT2).

## A first moment at nonorthogonal angles

For a fixed ordered output pair the space $`S=W_0+W_1`$ is already known at nonorthogonal angles. Work in its hyperbolic three-space, or embed its hyperbolic plane in one by the extension acting trivially on the extra normal. In the upper half-space model take $`B_0`$ with endpoints zero and infinity. Put the perpendicular foot at height one and take perpendicular endpoints $`\pm1`$ by rotating the coordinates. A transporter along that perpendicular with a rotation about it sends $`B_0`$ to $`B_1`$. Its complex displacement $`w`$ has real part $`u>0`$ and imaginary part equal to the needed twist. Every direct transporter has one of the two forms
```math
 P(w)T(z),\qquad P(w)T(z)J_0,\qquad
 P(w)=\begin{pmatrix}\cosh(w/2)&\sinh(w/2)\\\sinh(w/2)&\cosh(w/2)\end{pmatrix},
 \quad T(z)=\mathop{\mathrm{diag}}(e^{z/2},e^{-z/2}),\quad
 J_0=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
```
Indeed the displayed $`P(w)`$ translates and rotates on the axis with endpoints $`\pm1`$, and the diagonal and antidiagonal matrices exhaust the stabilizer of the unordered endpoints of $`B_0`$. For a pure translation of length $`jL`$ its trace is real and equals $`\pm2\cosh(jL/2)`$. The two traces here are $`2\cosh(w/2)\cosh(z/2)`$ and $`2\sinh(w/2)\sinh(z/2)`$ up to sign. Both factors involving $`w`$ are nonzero. In each branch there are at most two solutions modulo $`2\pi i`$ for $`z`$: solving for $`e^{z/2}`$ gives a quadratic, and the opposite trace sign merely negates that variable. Thus the total fiber has at most four oriented sources. By the same weight calculation,
```math
                N_{\ne\perp}(H)\le 2 N_{\mathrm{self}}(U_j).                 \tag{AT3}
```

## At a right angle the two self-arcs have the same foot

Here $`K=\ker(p_U|_{W_0})`$ is a spacelike line fixed pointwise by $`g`$. Every $`W_i`$ contains $`K`$, and consecutive planes intersect exactly in $`K`$. The future unit vector $`y_i\in W_i\cap K^\perp`$ gives the foot of the perpendicular to either neighbor: the segment to $`y_{i\pm1}`$ is perpendicular to their common tangent direction $`K`$. The original foot $`x`$ on $`B`$ equals $`y_0`$. Both arcs at $`B_1`$ therefore have the same foot, parallel transported tangents, and the same length $`u`$. Any other candidate over this triple must carry the intersection $`W_0\cap W_1`$ onto $`W_1\cap W_2`$, so it preserves $`K`$. It fixes $`K`$ pointwise because a pure boost has no eigenvalue $`-1`$. In the proof of (AT1) the residual proper orthogonal transformation now fixes a **vector** in a positive space of dimension at most two, hence is the identity. The triple has just one oriented preimage if it has any orthogonal one.

Fix an unoriented geometric record with a representative lift $`B_*`$. For a foot $`y\in B_*`$ and length $`u`$, let $`a_{y,u}`$ be the number of other lifts of that record having their perpendicular to $`B_*`$ at $`y`$, with length $`u`$ and parallel transported tangents. Let $`F_y`$ be the stabilizer of $`B_*`$ and $`y`$. Sum over records, feet modulo the setwise stabilizer of $`B_*`$, and realized lengths. Orbit–stabilizer and the distinct outer lifts give, for each fixed $`j`$,
```math
  2N_\perp(H)
   \le\sum_{\cosh u\le U_j}\frac{a_{y,u}(a_{y,u}-1)}{|F_y|},
  \qquad
  \sum_{\cosh u\le U_j}\frac{a_{y,u}}{|F_y|}
       =N_{1,\mathrm{self}}(U_j).                                           \tag{AT4}
```
The first sum can further require a specific angle $`\psi`$ between the two departing perpendiculars. The three points $`y_0,y_1,y_2`$ form an isosceles triangle with
```math
 \sinh(u/2)=\cosh\Delta\,\sinh(jL/2),\qquad
 \sin(\psi/2)=\frac{\cosh(jL/2)}{\cosh(u/2)}.                           \tag{AT5}
```
Use $`\sinh(d(y_0,y_2)/2)=\cosh\Delta\,\sinh(jL)`$ and the hyperbolic cosine rule at $`y_1`$.

In ambient $`\mathbb H^5`$ suppose distinct lifts have separation at least $`r>0`$. At fixed foot and length every neighbor gives a unit normal $`v\in S^3`$, determining the neighbor since its tangent is parallel. Two such feet at distance $`u`$ along normals $`v,v'`$ have distance $`d'`$ satisfying $`2\sinh(d'/2)=\sinh u\,|v-v'|`$. Thus the directions have chord separation at least $`2\sinh(r/2)/\sinh u`$. A Euclidean cap packing on $`S^3`$ permits at most $`C(1+\sinh u/\sinh(r/2))^3`$ candidates. For a specified first direction the allowed second directions in (AT5) lie on a round $`S^2`$ of radius $`\sin\psi`$, with the same chord separation. Packing on that sphere gives at most $`C(1+\sin\psi\,\sinh u/\sinh(r/2))^2`$, also when it degenerates to a point. Since $`\sin\psi\,\sinh u\le4\cosh(jL/2)\sinh(u/2)`$, (AT3) and (AT4) imply the ordinary first-moment bound
```math
  N(H)\le 2N_{\mathrm{self}}(U_j)+\tfrac12 C
    \min\left\{
      \left(1+\frac{\sqrt{U_j^2-1}}{\sinh(r/2)}\right)^3,
      \left(1+\frac{\cosh(jL/2)\sqrt{U_j-1}}{\sinh(r/2)}\right)^2
    \right\}N_{1,\mathrm{self}}(U_j).                                       \tag{AT6}
```

## An arithmetic first moment with polynomial loss in the trace degree

In the actual arithmetic packet the component acts faithfully by the primary real embedding of a six-dimensional quadratic space over the trace field of degree $`d`$. Every finite foot-and-axis stabilizer embeds by its tangent action into $`O(5)`$. Its eigenvalues are roots of unity and have degree over $`\mathbb Q`$ at most $`6d`$ since they solve the characteristic polynomial over the trace field. If an eigenvalue has order $`m`$, then $`\varphi(m)\ge\sqrt{m/2}`$, by multiplying the prime-power totient formulas. Hence $`m\le72d^2`$. A nonidentity stabilizer element has an eigenvalue at least $`4/m`$ in distance from one, by $`2\sin(\pi/m)\ge4/m`$. Distinct orthogonal matrices in the group consequently have Frobenius separation at least $`1/(18d^2)`$, by applying the estimate to their quotient. Packing inside the cube $`[-1,1]^{25}`$ gives the uniform cardinality bound
```math
                 |F_y|\le P(d)=(1+360d^2)^{25}.                        \tag{AT7}
```
For instance subdivide each coordinate interval into $`\lceil360d^2\rceil`$ equal parts: each cell has Frobenius diameter at most $`1/(36d^2)`$.

For an orthogonal source, all candidates over an ordered target pair $`B,B'`$ carry the **fixed** common perpendicular foot on $`B`$ to the one on $`B'`$. The quotient of any two candidates belongs to $`F_y`$, even when their powers differ. Therefore the number of oriented preimages at a single power, or summed over all powers, is bounded by $`P(d)`$. In particular (AT3) gives $`N(H)\le 2 N_{\mathrm{self}}(U_j)+\tfrac12 P(d)N_{1,\mathrm{self}}(U_j)`$, without using spherical packing.

There is a common bound over many powers at nonorthogonal angles as well. The oriented stabilizer of each packet axis has longitudinal displacement in $`L\mathbb Z`$, including elements with rotational part, by the binary unit calculation in (JP3). Its zero-displacement subgroup is contained in $`F_y`$. Assume $`JL\le2`$ and that on the target range
```math
                 \sinh(u/2)>\frac{\cosh(1)}{\sinh(L/4)} .               \tag{AT8}
```
Both $`|\cosh(w/2)|`$ and $`|\sinh(w/2)|`$ dominate $`\sinh(u/2)`$; the same inequalities bound the $`z`$-factors below by $`\sinh(|\Re z|/2)`$. Hence in either transporter branch all candidates obey $`|\Re z|<L/2`$. The quotient of two candidates in the same branch preserves the orientation of $`B`$ and has longitudinal displacement of magnitude $`|\Re z-\Re z'|<L`$. It is therefore in the same zero-displacement group, giving at most $`P(d)`$ candidates per branch over **all** $`1\le j\le J`$. Including the orthogonal case gives
```math
             N_{\mathrm{self}}(U_J)\ge \frac{2J}{3P(d)}\,N(H).               \tag{AT9}
```
Here (AT8) is required for outputs in the nonorthogonal branch only. In bounded-measure families of growing trace degree it eventually holds on the entire packet: (AX1) gives $`\cosh u\ge e^{c d}`$ for some $`c>0`$, and Dobrowolski's bound for the primitive nontorsion unit of degree at most $`2d`$ gives $`L^{-1}=e^{o(d)}`$. Thus the loss $`P(d)`$ is independent of the height and has degree-root tending to one. This transfers the actual angle distribution to self-return counts; a lower bound for how many geometric records carry the mass is still needed. [Axis stabilizers](joint-binary-quaternion-packet.md). [Uniform arithmetic separation (AX1)](integral-norm-plane-projections-and-explicit-collars.md). [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).
