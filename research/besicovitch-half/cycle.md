# The exact four-point obstruction for OneMinM

The infinite question in [De Lellis, Glaudo, Massaccesi and Vittone, p. 4, item (b)](https://arxiv.org/pdf/2404.17536v2#page=4) asks whether their quantity $`\mathrm{OneMinM}_\sigma`$ is positive for every $`\sigma`$ above the bound from their trapezoid. Here is an exact result for the smallest possible one-stable sets. It also applies to any larger set that contains such a set through its distinguished point. We use the closed distance inequalities, so the argument includes limiting configurations. The full infinite question and [Besicovitch's one-half problem](https://github.com/1337isnot1337/solved-conjectures/issues/3041) remain open in this note.

Write $`c=2\sigma`$, $`k=2c-1`$ and let $`c_0`$ be the unique real zero of

```math
4c_0^3-8c_0^2+6c_0-3=0.
```

The derivative is strictly positive and $`9/7<c_0<13/10`$. Let $`O`$ be the distinguished origin. A packing uses disjoint open balls of radii $`r_i\le1`$ centred at selected points $`x_i`$. Write $`S=\sum r_i`$, $`D`$ for the diameter of their union and $`R=\max_i(|x_i|+r_i)`$. Only positive radii contribute. A packing wins if $`cS>\min(D,1/2+R)`$.

**Four-point claim.** Let $`A=O,B,C,D'`$ be four points in that order with all four side lengths at most one and both diagonals of length at least $`c`$. If $`c>c_0`$, there is a winning packing. The proof uses only triangle inequalities and Ptolemy's inequality. At equality $`c=c_0`$, the only quadruple without a winning packing, up to congruence and relabeling, is the trapezoid in [Section 9.2](https://arxiv.org/pdf/2404.17536v2#page=30).

In fact each vertex of a one-stable set must have two neighbours at distance at most one from it and at least $`c>1`$ from each other. On just four vertices the graph of distances at most one has minimum degree two. It cannot be complete, and a graph missing only one edge has a degree-two vertex whose neighbours are adjacent. Hence the graph is a four-cycle. Both diagonals then have length at least $`c`$. No smaller set works.

## The diameter constraint

Use the labels

```math
b=AB,\qquad y=BC,\qquad a=CD',\qquad x=D'A,\qquad
e=AC,\qquad d=BD'.
```

Interchange $`B,D'`$ if necessary so that $`s=a+b\le x+y`$. Assume $`c\ge c_0`$ and there is no winning packing. By Ptolemy

```math
de\le ab+xy,\qquad u:=de-1\le ab,\quad u\le xy.
```

In particular each side is at least $`u\ge32/49`$, $`d,e\le14/9`$ and $`s\ge2\sqrt u>8/5`$.

Choose $`r_A+r_B=b`$ and $`r_C+r_{D'}=a`$. Prescribe

```math
r_A+r_C=z=(s+d-e)/2,\qquad
r_A+r_{D'}=w\in[s-y,x].
```

These four equations have a unique solution. Both $`w`$ and $`s-w`$ belong to $`[s-1,1]`$, so

```math
\max(|z-w|,|z+w-s|)\le (2-s+|d-e|)/2 < 1/2.
```

The two differences are $`r_C-r_{D'}`$ and $`r_A-r_B`$. Hence the radii are positive and at most one. The diagonal sums are at most $`1+|d-e|/2<9/7`$, so all disjointness constraints hold. Diameter terms along sides are at most two, strictly below $`cs`$. Both diagonal terms equal $`(s+d+e)/2`$. Therefore

```math
ks\le d+e. \tag{1}
```

## Coarse bounds for a second packing

Here are three consequences of (1).

* First $`d,e<4/3`$. Otherwise $`2(11/7)\sqrt{de-1}>d+e`$, contradicting (1). Indeed the difference is increasing in each variable on $`d,e\ge9/7,\ de\le2`$, and positive at $`(4/3,9/7)`$ and at the reversed pair. Thus $`s<56/33`$.
* Next $`xy\ge de-s^2/4\ge de-(d+e)^2/(4k^2)>49/50`$. The last expression before the strict comparison is increasing in both variables on the stated range and is at least $`(9/7)^2(1-(7/11)^2)=5832/5929`$. Thus $`x,y>49/50`$.
* Finally $`b<49/50`$. Indeed $`k(b+(de-1)/b)\le d+e`$ by (1). The left side minus the right side increases in $`d,e`$ for fixed $`b\le1`$. Thus $`b+(32/49)/b\le18/11`$. At $`b=49/50`$ the left side exceeds $`18/11`$ and is increasing thereafter.

## The constraint from the origin

Use the same two sums $`b,a`$, this time taking

```math
r_C=(a+x-e)/2,\qquad r_{D'}=(a+e-x)/2,\qquad
r_A=x-r_{D'},\qquad r_B=b-r_A .
```

The preceding bounds give $`0<r_C,r_{D'}<a`$ and $`0<r_A=(3x-a-e)/2<b`$. The remaining side sum is $`r_B+r_C=s-x\le y`$. The diagonal sums are $`2x-e<e`$ and $`s+e-2x<56/33+4/3-2(49/50)<d`$. Therefore this too is an admissible packing.

Now $`e+r_C=x+r_{D'}=(e+x+a)/2`$. Also $`b+r_B=2b-x+r_{D'}\le x+r_{D'}`$ since $`b<x`$, and $`r_A\le x`$. We conclude

```math
ks+b\le 1+e+x\le 2+e. \tag{2}
```

## The cubic

For fixed $`b\le1`$ we have $`s\ge b+(de-1)/b`$. In each of (1) and (2) substitute this lower bound on the left. In the resulting inequalities the left side minus the right side increases strictly in each of $`k,d,e`$. Decreasing them to $`k_0=2c_0-1,c_0,c_0`$ yields

```math
f(b)\le 2c_0,\qquad f(b)+b\le 2+c_0,\qquad
f(t)=k_0(t+u_0/t),\quad u_0=c_0^2-1.
```

Both inequalities are strict if $`c>c_0`$ or either diagonal exceeds $`c_0`$. Set $`b_*=2-c_0`$. The cubic gives $`f(b_*)=2c_0`$ exactly. The function $`f`$ is strictly decreasing up to $`\sqrt{u_0}>b_*`$, so the first inequality forces $`b\ge b_*`$. But $`f(t)+t`$ is strictly increasing for $`t\ge u_0`$, since there its derivative is at least $`1-k_0(1/u_0-1)>0`$ by $`k_0<8/5`$ and $`u_0>32/49`$. We have $`b_*>u_0`$ by $`c_0<13/10`$. The second inequality now forces $`b=b_*`$. This precludes strictness and hence proves the claim for $`c>c_0`$.

At equality both diagonals are $`c_0`$, $`a=u_0/b_*`$, and Ptolemy forces $`x=y=1`$. These six distances determine the configuration up to congruence. They agree with the cited trapezoid, whose bases are $`b_*`$ and $`a`$ and whose legs have length one.

## Sharpness

For completeness there is also a short check that the displayed trapezoid has no winning packing. In this paragraph $`c=c_0`$ and $`b=b_*`$. When all four radii are positive,

```math
S\le a+b,\qquad
D\ge c+S/2,\qquad R\ge(c+1+r_C+r_{D'})/2.
```

The first two inequalities give $`cS\le D`$ because $`k(a+b)=2c`$. The last gives

```math
2cS-2R\le 2cb+ka-c-1=k(a+b)+b-c-1=1.
```

These are the four-point estimates of [Section 9.2.2](https://arxiv.org/pdf/2404.17536v2#page=31). For a packing with two or three positive radii, the two largest add to at least $`2S/3`$, so $`D\ge4S/3>cS`$. For a pair, $`S\le R`$ follows from $`S\le |x_i-x_j|\le |x_i|+|x_j|`$ by adding $`S`$ and taking the larger radial term. With three radii we again have $`S\le R`$. Indeed, for triples $`ABC,ABD',ACD',BCD'`$ respectively, the side between the two vertices other than $`C,D',C,D'`$ respectively is no longer than the distance from the origin to that remaining vertex. In every triple the sum of the radii is at most half the perimeter, hence $`S\le(2+c)/2`$, and in every pair $`S\le c`$. Thus $`(c-1)S<1/2`$ suffices for both cases. With just one positive radius the assertion is immediate.

## Scope

The four-point conclusion is uniform for each fixed $`c>c_0`$ by compactness. Indeed normalize $`A=O`$. If the winning margin could tend to zero, take a convergent subsequence and shrink every positive radius of a winning packing of its limit by twice the maximum displacement. The same strict inequality would hold with a fixed positive margin on the tail. Thus a set with arbitrarily small packing score cannot contain a four-cycle of this kind through its origin.
