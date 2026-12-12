# Nonlinear projections exclude skew Salem returns at the discriminant scale on most records

Let $`F`$ be the totally real trace field of a Salem number $`\lambda\le B`$. Put $`d=[F:\mathbb Q]`$ and $`D=|\mathrm{disc}(F)|`$. Work on the principal binary slice in hyperbolic dimension five, with even $`d`$ and quaternion algebra split at every finite place. Take $`d\to\infty`$ with $`D^{1/d}\to\infty`$. There are constants $`\xi,c>0`$ depending at most on $`B`$ such that the full weighted count of ordered skew perpendiculars, including self-returns, satisfies
```math
       \frac{N_2(\mathop{\mathrm{arcosh}} H)}{m_H}\le D^{-c},
              \qquad 1\le H\le D^{1+\xi}.                             \tag{NP1}
```
Here $`H`$ bounds the hyperbolic distance cosine and $`m_H`$ is the proper quaternion mass. The estimate applies at every tangent angle for which the quaternion projection has rank two. The counting input is a power saving for algebraic integers with bounded compact conjugates in a thin interval of relative norms. The earlier all-angle estimate gave vanishing for cutoffs $`D^\theta`$ with $`\theta<6/7`$. [Definition of the count and Gram weights RT1–RT3](rank-two-short-perpendicular-incidence.md). [Gaussian interval estimate GI1 and earlier bound GI6](gaussian-interpolation-for-short-perpendiculars.md).

## Integral traces in a thin norm interval

Write $`E=F(\lambda)`$, with involution $`b\mapsto\bar b`$. At the primary place use subscripts $`+,-`$ for the two real embeddings. An actual binary projection has the form $`a x+b\bar x`$ with $`a,b\in O_E`$. Every compact conjugate of each coefficient has modulus at most one. With $`r=\sqrt{a_+a_-}`$ and $`r_b=\sqrt{b_+b_-}`$, both positive, the distance and angle relations give
```math
          r+r_b=h,\qquad |r-r_b|=|\cos\theta|\le1.                    \tag{NP2}
```
The squared norms are relative norms at the primary place. In the following counts one can fix the signs of the two real embeddings of each coefficient to be positive, recording its common sign separately. Independently multiplying each coefficient by an even power of the positive primitive relative unit is allowed by the two translation actions. Choose those powers so that the first embedding of each absolute-sign representative lies between its geometric mean and $`B^2`$ times that mean. The primitive generator is at most $`\lambda`$. Thus both real embeddings are $`O_B(r+1)`$. Choosing one normalized pair per orbit bounds all binary-map orbits by the count of the actual pairs of algebraic integers in these boxes. [Separate integrality IPR1](integral-binary-coefficients-and-coplanar-axis-counts.md). [Coefficient action and archimedean norms RT2](rank-two-short-perpendicular-incidence.md#counting-the-binary-maps).

Choose $`m=\lceil\log 2/\log\lambda\rceil`$ and put $`g=\lambda^m-\lambda^{-m}`$. Its primary value $`g_+`$ lies in $`[3/2,2B]`$, while all its compact values have modulus at most two. For an integral coefficient $`z`$ of the preceding type, the two elements
```math
             z+\bar z,\qquad g(z-\bar z)                               \tag{NP3}
```
belong to $`O_F`$, have compact absolute values at most two and four, and determine $`z`$. Adding two trace coordinates or two scaled anti-trace coordinates only doubles those compact bounds. For any fixed compact bound, GI1 bounds the number of such field elements in an arbitrary primary interval of length $`l`$ by
```math
             C^d(1+\sqrt l+l/\sqrt D).                                \tag{NP4}
```
Here and below constants in the bases of exponentials may depend on the fixed compact bounds and on $`B`$. This holds for translated intervals, irrespective of where their centers lie.

Fix a dyadic scale $`S\le r<2S`$ with $`D^{4/5}\le S\le D^{1+\xi}`$. The argument works with any sufficiently small fixed positive $`\xi`$ to be chosen below. For each choice of $`a`$ normalize $`b`$ as above and put
```math
 s_b=\frac{b_+-b_-}{2r},\qquad t_b=\frac{b_++b_-}{2r},\qquad
 f(x)=\sqrt{1+x^2},\qquad \delta=S^{-1}.                              \tag{NP5}
```
Both coordinates stay in a fixed bounded interval depending only on $`B`$. Since $`t_b>0`$ and $`t_b^2-s_b^2=(r_b/r)^2=1+O(\delta)`$, one has $`t_b=f(s_b)+O_B(\delta)`$. For a given $`\delta`$-interval of $`s_b`$, its anti-trace coordinate in (NP3) belongs to a primary interval of bounded length. The same holds for the trace coordinate because $`f`$ is Lipschitz. Hence at most $`C_B^d`$ actual $`b`$ occur in any such cell by (NP4).

Let $`X`$ be the set of all these $`s_b`$ for fixed $`r`$ and let $`Y`$ be the corresponding set of $`t_b`$. For any of the sets $`X,X+X,Y+Y`$, the number of cells of length $`\delta`$ meeting it inside an interval of length $`l\ge\delta`$ in the bounded chart is at most
```math
                C_B^d(lS)^{1/2} S^{\xi/2}.                            \tag{NP6}
```
Indeed the applicable trace or scaled anti-trace in (NP3) ranges through an interval of length $`O_B(lS)`$, with bounded compact coordinates even after addition. Apply (NP4) and use $`S\le D^{1+\xi}`$. Enlarging the cells by a fixed factor changes only the constants. Our hypothesis on the root discriminant ensures that $`C_B^d=S^{o_B(1)}`$ throughout this range. The arithmetic restriction is present both on the observed coordinates and on their sums.

## Nonlinear projection of pairs of coefficients

Use the fixed analytic function of two variables
```math
                      P(u,v)=f(u)+f(v-u).                              \tag{NP7}
```
It is not an analytic special form in the sense of Raz and Zahl. On any open set where $`P_uP_v\ne0`$, an expression $`h(A(u)+B(v))`$ forces $`\partial_u\partial_v\log|P_u/P_v|=0`$. For (NP7), with $`p=f'(u)`$ and $`q=f'(v-u)`$, the ratio is $`(p-q)/q`$. Differentiating first in $`v`$ gives $`-p f''(v-u)/(q(p-q))`$ for the derivative of its logarithmic absolute value. At $`(u,v)=(0,1)`$ its derivative in $`u`$ equals $`f''(0)f''(1)/f'(1)^2=1/\sqrt2`$. The numerator after clearing denominators is real analytic on the plane and is therefore nonzero on some open subset of every open rectangle. Affine rescalings in the two separate coordinates preserve this obstruction.

Apply Theorem 1.18 of Raz and Zahl with $`\alpha=\kappa=1/2`$. In fixed coordinates on a square containing the bounded chart, the theorem provides constants $`\varepsilon_0,\eta_0>0`$. If two input sets are unions of $`\delta`$-intervals and their intersections with intervals $`I`$ have length at most $`|I|^{1/2}\delta^{1/2-\eta_0}`$, then every union $`G`$ of $`\delta`$-squares in their product with area at least $`\delta^{1+\eta_0}`$ has image of length at least $`\delta^{1/2-\varepsilon_0}`$ under (NP7). One first rescales the two coordinates of the chart to $`[0,1]^2`$, using the resulting fixed analytic function. All interval lengths and covering counts change by at most fixed factors. [Raz and Zahl, *On the dimension of exceptional parameters for nonlinear projections, and the discretized Elekes–Rónyai theorem*, Theorem 1.18, p. 7](https://arxiv.org/pdf/2108.07311#page=7).

Select one $`s_b`$ from each occupied cell, retaining a fixed positive fraction to make them $`\delta`$-separated. Write $`M`$ for the size of this subset. From all ordered pairs $`(x,x')`$ of selected points make the points $`(u,v)=(x,x+x')`$. This linear transformation has a bounded inverse. Thus at least a constant times $`M^2`$ distinct grid squares meet these points, and their union $`G`$ has area at least a constant times $`M^2\delta^2`$. Its input coordinate sets are the cell neighborhoods of $`X`$ and $`X+X`$. Estimate (NP6) gives the required nonconcentration for all sufficiently large $`d`$ when $`\xi/2<\eta_0`$. For $`|I|<\delta`$ use the direct bound $`|I|`$. Throughout those squares the value of $`P`$ is within $`O_B(\delta)`$ of $`Y+Y`$ since $`t_b=f(s_b)+O_B(\delta)`$. Consequently its image has length at most $`S^{-1/2+\xi/2+o_B(1)}`$ by (NP6).

Choose $`0<c_0<\min(\eta_0/4,1/20)`$. If $`M\ge S^{1/2-c_0}`$ then the area hypothesis holds, whereas the image upper bound contradicts the theorem provided $`\xi/2<\varepsilon_0`$. Using the bounded multiplicity per cell proved after (NP5), we conclude that at each fixed $`a`$ the number of normalized integral coefficients $`b`$ is at most
```math
                       C_B^d S^{1/2-c_0}.                              \tag{NP8}
```
All fields, norm centers and dyadic scales in this range use the same chart and the same nonlinear function. This is the saving over a direct trace-field interval count.

## The weighted geometric count

Each coordinate of $`a`$ in (NP3) lies in a primary interval of size $`O_B(S)`$. By (NP4) there are at most $`C_B^d S^{1+\xi}`$ possibilities for $`a`$. For each resulting map the Gram determinant bound RT3 and the quaternion genus mean IG13 give at most $`C_{B,e}^d D^{-5/2+e}S^{1+2e}`$ in normalized mean multiplicity, for every fixed $`e>0`$. The translation and reversal weights only decrease the upper count as in RT1. Thus the contribution at the dyadic scale $`S`$ to the left side of (NP1) is at most
```math
          C_{B,e}^{d} D^{-5/2+e} S^{5/2+\xi-c_0+2e}.                 \tag{NP9}
```
Choose $`\xi,e>0`$ sufficiently small that $`\xi/2<\min(\eta_0,\varepsilon_0)`$ and $`-5/2+e+(1+\xi)(5/2+\xi-c_0+2e)<-c_0/2`$. Summing over $`O(\log D)`$ dyadic scales preserves a fixed power saving. The arcs with $`r<2D^{4/5}`$ have $`h\le4D^{4/5}+1`$ by (NP2). Their count also has a fixed power saving, by GI6 since $`4/5<6/7`$. This proves (NP1). [Rank-two Gram determinants and stabilized counts](rank-two-short-perpendicular-incidence.md#one-quaternion-gram-matrix-per-binary-map). [Uniform quaternion pair mean IG13](integral-gram-pairs-in-the-quaternion-genus.md#6-a-uniform-upper-bound-on-bounded-salem-families).

In particular, at $`H=D^{1+\xi}`$ the probability of a principal geometric record incident to any skew arc up to that height is at most $`D^{-c'}`$ for some $`c'>0`$. This follows by counting the incoming pure-translation orbits at each record, or by the record-removal bound CP5. At the same height ED1 and its mean lower bound give at least $`c_B^d H^3/D^2`$ incoming parallel-tangent orbits on a set of probability $`1-D^{-c''}`$, for a positive constant $`c''`$. Intersecting the sets shows that almost every principal record has many incoming arcs and that **all** its incoming perpendiculars from the principal slice up to this cutoff have parallel transported tangents. The coplanar arcs still constrain physical collars, and the absolute weighted period required for the uniform Salem gap remains open. [From arc mass to record probability](common-perpendiculars-and-normal-directions.md#from-a-perpendicular-count-to-a-retained-mass). [Parallel-arc mean and concentration ED1](endpoint-distribution-of-all-parallel-tangent-perpendiculars.md).

## Short chains of retained lifts lie in one hyperbolic plane

Let $`T=\mathop{\mathrm{arcosh}}(D^{1+\xi})`$ and discard every record incident to a skew perpendicular of length at most $`T`$. Keep all physical lifts of the remaining records in each universal cover. Write $`L`$ for the common primitive pure period. Join two distinct retained axes by an edge when their distance is at most $`R=(T-2L)/2`$. Every connected component containing an edge lies in a single hyperbolic plane defined over $`F`$. The assertion applies to chains of arbitrary length.

Indeed, view the geodesic axes as projective lines of their rational Lorentz two-planes. Any two retained axes at distance at most $`T`$ are coplanar. Their two-planes intersect in the spacelike line of their common transported tangent. This follows either from the two tangents at the perpendicular or from the kernel of the rank-one quaternion projection. Distinct lifts are ultraparallel. [Intersection exclusion and the two ranks](integral-binary-coefficients-and-coplanar-axis-counts.md#distances-at-every-degree).

Suppose two axes $`B_1,C_1`$ are both adjacent to $`A_1`$. The lines $`A_1,B_1`$ span a rational projective plane $`\Pi`$ of real Lorentz signature $`(2,1)`$, writing the signature as positive and negative indices. The pure translation $`g`$ of $`A_1`$ fixes its orthogonal complement pointwise, so preserves $`\Pi`$. The two lines $`B_1,gB_1`$ meet $`A_1`$ in different points: a boost fixes only the two null points on its projective axis, while the common tangent is spacelike. Hence the three lines $`A_1,B_1,gB_1`$ have no common projective point.

Translate $`C_1`$ by a power of $`g`$ to bring its closest foot on $`A_1`$ within $`L/2`$ along the axis of the foot from $`B_1`$. The distances from this translated line to $`B_1`$ and $`gB_1`$ are at most $`2R+3L/2<T`$ by following the two perpendiculars and the intervening segment. Thus the translated line meets all three projective lines, unless it already coincides with one of them. A line outside $`\Pi`$ could only meet them all in a single common point. It follows that $`C_1`$ lies in $`\Pi`$ as well. The two axes of an edge determine their plane uniquely, so propagating along edges proves the component assertion.

The pure translations of two adjacent axes preserve the component, since each fixes a vertex and preserves the graph. They act on its plane as two hyperbolic isometries with disjoint fixed-point pairs. In particular the component contains infinitely many lifts, including all translates of one axis by the powers of the other, and its stabilizer contains a nonelementary discrete group of isometries of that plane. This gives a surface description whenever such a short edge occurs. The mean number of coplanar arcs at the larger cutoff $`T`$ does not assert that any edge occurs at the shorter cutoff $`R`$.
