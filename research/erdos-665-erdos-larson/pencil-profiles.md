# How far a pencil coloring is from a modular partition

For a plane of order $q=3d+1$, consider the following attempt at the [three-class partition test](modular-partitions.md). Choose a point $O$. Take $d$ whole rays of each of three colors in its pencil, omitting $O$ from every ray. Color $O$ and the remaining two rays $X,Y$ to make the three point classes equal. For *any* such completion and *any* three candidate profiles modulo a prime $p$, at least $d^2$ lines avoiding $O$ have none of the three profiles. This count is sharp, even if the candidate profiles are allowed to depend on the coloring. Equal line-class sizes would be a further constraint.

Here the profile of a line is the vector of its three color counts. Pencil colorings also occur in work on internal partitions of projective planes, where the degree conditions and the number of parts differ. [Nagy, Construction 4.1](https://doi.org/10.1002/jcd.21956)

## The exact deficit

Each color class needs $3d^2+3d+1$ points. After the whole rays and $O$ have been colored, write $c_i$ for the number of remaining points required of color $i$. The three quotas are $2d,2d+1,2d+1$ in some order. Write $x_i,y_i$ for the respective multiplicities on $X,Y$, excluding $O$. Then $x_i+y_i=c_i$ and each ray has $q$ points. The $q^2$ ordinary lines correspond bijectively to pairs in the Cartesian product of these rays. A pair of colors $i,j$ gives the profile $d\mathbf{1}+e_i+e_j$.

The three profiles from **distinct** colors remain distinct modulo every prime. They are different from all profiles from two equal colors, including when $p=2$ merges the three equal-color possibilities. For $i\ne j$ put $t_i=x_i-c_i/2$. The number of ordinary lines of that mixed type is
```math
x_i y_j+x_j y_i=c_i c_j/2-2t_it_j.
```

We have $\sum t_i=0$ and $|t_i|\le d+1/2$. If the product $t_i t_j$ is positive, it is at most $(t_i+t_j)^2/4\le(d+1/2)^2/4$. Thus every mixed profile occurs at least $2d^2-(d+1/2)^2/2$ times. For integer $d\ge2$ this exceeds $d^2$, and for $d=1$ rounding up suffices.

If all three mixed profiles are selected, the omitted lines number $\sum_i x_i(c_i-x_i)$. This concave function on the box $0\le x_i\le c_i$ sliced by $\sum x_i=q$ attains a minimum at a vertex. At a vertex at least two coordinates are endpoints. Those endpoints must be zero and a full quota, since one quota is less than $q$ and any two sum to more than $q$. If coordinate $i$ is full and $k$ is zero, the only contribution comes from the third color and equals $(q-c_i)(q-c_k)\ge d^2$. If a mixed profile is omitted instead, its count alone gives the required lower bound.

Equality is attained by putting all $2d+1$ points of one large-quota color on $X$, and all $2d+1$ of the other on $Y$. Fill the remaining $d$ positions on each ray with the color of $O$. The lines omitted by the three mixed profiles are exactly the $d$ by $d$ grid of pairs of that last color.

## The point set needed to repair it

Recoloring $a$ points can change the profiles of at most $a(q+1)$ lines. Hence every equal three-class point coloring with at most three ordinary profiles modulo $p$ differs from every such pencil coloring on at least $\lceil d^2/(q+1)\rceil$ points, regardless of where the three profiles are chosen.

For the equality example, suppose that the correction is supported on a set $R$ meeting every line in at most $K$ points and that the desired three profiles are the original mixed ones. At least $d-K$ rows and $d-K$ columns of the omitted grid have their endpoint outside $R$. For $d>K$, choose exactly $d-K$ of each. A correction off $X\cup Y$ belongs to at most $d-K$ of these grid lines, since there is only one line to each chosen row endpoint. Neither $O$ nor any other point on $X\cup Y$ can repair one of them. Covering this subgrid therefore requires at least $d-K$ correction points off both rays.

The set supplied by an Erdős–Larson witness has $q$ points with bounded line intersections. That size is compatible with these necessary bounds. Whether it can meet the required grid lines and correct their residues simultaneously is unresolved.
