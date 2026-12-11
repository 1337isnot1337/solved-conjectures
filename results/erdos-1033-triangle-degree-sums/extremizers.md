# Equality forces the four degree classes

Use the [cut notation](cut.md). Work with a symmetric measurable edge weight in $`[0,1]`$ on a probability space, and assume $`D\ge1/2`$ and $`d(v)+d(w)\le y-D`$ on positive-weight pairs in $`B`$, up to null sets. We describe equality at mean degree $`1/2`$. All assertions about sets and weights here are up to null sets.

If $`c\le0`$ the bound $`2ak\le1/2`$ forces $`a=k=1/2`$. Then $`D\ge1/2`$ forces a complete cut, and the total mean forces $`B`$ to be independent. This is the balanced bipartite case.

Otherwise the [optimization](optimization.md) forces $`L=L_0`$ and the unique maximizing $`a,c`$. In particular $`s=(L_0-1)c\gt0`$. Define

```math
x=c+s,\qquad m=M/x,\qquad p=c-s+m,\qquad w=1-a-p-x.
```

The four classes have masses $`a,p,x,w`$, approximately $`0.42728,0.24709,0.07094,0.25469`$. Their degrees are $`D,t+s,t-s,t`$ respectively if the triangle bound also holds. Without that bound, $`D`$ is only the mean on $`A`$.

## Recovering the classes

The set of vertices of deficit at least $`s`$ has mass at least $`c+s`$. Indeed for excess arbitrarily close to $`s`$ the corresponding statement holds with that excess in place of $`s`$, so use continuity of measure from above. Equality in the deduction $`2s^2`$ in (1) of the cut argument forces exactly this mass and no other positive deficits. The extra term proportional to $`u-r`$ rules out deficits above $`s`$. Denote the deficit class by $`X`$. It has mass $`x`$.

All missing cross weight must be on $`X`$, since the allowance $`sM/(c+s)`$ is tight. On $`X`$ all internal incidences must receive weight $`s/(c+s)`$. Hence their other ends have excess exactly $`s`$. Every vertex of positive excess has positive internal degree and sends only to $`X`$, so almost all positive excesses equal $`s`$. These vertices form a class $`P`$ of internal degree $`c+s=x`$, complete to $`X`$. On $`X`$ the internal degree is thus the mass of $`P`$. As $`q=c-s+m(v)`$ there, $`m(v)`$ is constant, equal to $`m`$, and $`P`$ has mass $`p`$.

The remaining class $`W`$ in $`B`$ has mass $`w`$. It is complete to $`A`$ and has only internal neighbors in $`W`$ within $`B`$, with internal degree $`c`$. In particular if all triangles have degree sum at most $`y`$ then almost every vertex of $`A`$ has degree at most $`y-2t=D`$ by using edges of $`W`$. Equality in the mean makes $`A`$ regular as well.

As previously observed in [Section 6(a)](https://github.com/ukniusanqian-alt/erdos1033-bounds/blob/e0942c817/k3/RESULTS.md), one may vary the regular graphon on the final class. This derivation permits arbitrary regular structure inside $`W`$ and arbitrary weights between $`A`$ and $`X`$ with the required marginals. It does not assert uniqueness of a graphon.

## Attainment and finite approximation

The following realization is [Wouter CvB's optimized butterfly](https://woutercvb.github.io/Erdos1033_smalloptimization.pdf) in these coordinates. Put $`D=y-2(a+c)`$, $`M=a(1-a-D)`$. Take independent $`A,P,X`$ and split $`W`$ into two equal independent sets. Make $`AP,AW,PX`$ complete, use weight $`1-m/a`$ between $`A`$ and $`X`$, and weight $`2c/w`$ between the two halves of $`W`$. Take all other weights zero. The [exact calculation](check.py) gives $`0\lt m\lt a`$, $`D\gt 1/2`$ and $`0\lt 2c\lt w`$.

The degree on $`A`$ is $`1-a-xm/a=D`$. On $`P,X,W`$ the degrees are $`t+s,t-s,t`$. All triangles have sum $`y`$. The excess integral is

```math
s(p-x)=sM/(c+s)-2s^2,
```

so equality in the scalar problem gives mean degree $`1/2`$.

Increase the last weight by an arbitrarily small positive amount. This raises the mean strictly, with an arbitrarily small change in both triangle sums. Approximate the four masses and the two partial weights by rationals preserving total mass one, the strict inequalities on the weights, $`D\gt1/2`$ on $`A`$, and the strict excess of the mean over $`1/2`$. To realize a rational weight $`j/b`$ between two classes, split each into $`b`$ equal parts labelled modulo $`b`$ and join pairs for which the difference of labels belongs to a fixed set of $`j`$ residues. At every sufficiently divisible order these graphs realize the prescribed degrees exactly.

For each fixed approximation, pad to any larger order from the nearest lower multiple by adding isolated vertices to $`B`$. The strict edge and mean-degree inequalities persist for all sufficiently large orders. The degree on $`A`$ remains constant. Every edge in $`B`$ has a common neighbor in $`A`$. This proves asymptotic sharpness for the class in the [theorem](README.md).
