# Excluding another point near the interior of an arc

Let $`X`$ be the support of a Radon measure in the plane with $`\mu(B(x,r))\ge cr`$ at every support point and radius and $`\mu(E)\le\operatorname{diam}E`$ for all bounded Borel sets. These are the hypotheses in [Farag's reduction, Proposition 10](https://ems.press/content/serial-article-files/38009#page=6).

**Claim.** Suppose $`c\ge6/5`$. Let $`J\subset X`$ be a compact simple rectifiable arc with endpoints $`a,b`$. If $`y\in X\setminus J`$ and $`d=\operatorname{dist}(y,J)`$, then

```math
\min(|y-a|,|y-b|)<6d .
```

In particular every interior point of the arc has a neighbourhood in $`X`$ contained in that arc. A proper, locally rectifiable embedded copy of the real line in $`X`$ must be all of $`X`$.

Rescale lengths and mass by $`d`$ so $`d=1`$. Take $`y=0`$ and suppose both endpoints are at distance at least six from zero. Let $`x\in J`$ be a nearest point. We have $`|x|=1`$. On each side of $`x`$ take the subarc out to its first point of norm six. Regard these as arms starting at $`x`$. For any initial pieces of the arms of total length $`L`$, the measure of the pieces together with the disjoint open unit ball at zero is at least

```math
c(1+L/2).
\tag{1}
```

Indeed the measure of an arc is at least $`c/2`$ times its length by differentiation with respect to length on the arc, using the almost everywhere unit density of that length. A single point carries zero mass.

## Balancing the two arms

Choose initial pieces so that their maximum norms both equal some $`R`$ and the diameter of the two pieces taken together equals $`D=R+1`$. Here is a continuity argument justifying the choice. Parametrize each arm on $`[0,1]`$ starting at $`x`$ and let $`R_i(t)`$ be the maximum norm up to parameter $`t`$ on arm $`i`$. Both functions are continuous and nondecreasing, with common endpoints 1 and 6. At the initial pair of parameters the diameter is zero. At the final pair of parameters, $`L\ge10`$ and (1) gives mass at least $`36/5>7`$. All distances involving the unit ball are at most seven, so the diameter of the two arms exceeds seven.

For $`\varepsilon>0`$ increase the common value of $`R_i(t_i)+\varepsilon t_i`$ from one to $`6+\varepsilon`$. The two parameters vary continuously. At some stage the joint diameter equals $`1+(R_1(t_1)+R_2(t_2))/2`$. Take a convergent subsequence as $`\varepsilon`$ tends to zero. This proves the assertion.

The diameter after adjoining the unit ball is still $`D`$, hence

```math
D\ge\frac35(L+2).
\tag{2}
```

A diametral pair $`p,q`$ must have its points on opposite arms. Otherwise one arm has length at least $`D`$ and the other at least $`R-1=D-2`$, contradicting (2).

## Projecting the diametral pair to the circle

Set $`p'=Rp/|p|`$ and $`q'=Rq/|q|`$. Then $`|p'-q'|\ge D`$. Indeed $`D>R`$, so the scalar product of $`p`$ with $`p-q`$ is positive. Moving $`p`$ radially outwards increases the distance, and the same argument applies to $`q`$.

The arm containing $`p`$ has length at least $`|x-p'|`$. If the arm reaches norm $`R`$ after passing through $`p`$, this follows from $`|x-p|+R-|p|\ge|x-p'|`$. Otherwise take an earlier point $`w`$ with $`|w|=R`$. For $`z`$ on the circle of radius $`R`$ we have $`|x-z|=|R^2 x-z|/R`$, since $`|x|=1`$. Hence

```math
|x-p'|-|x-w|\le |w-p'|/R\le |w-p|.
```

The second comparison follows from

```math
|w-p|^2=(R-|p|)^2+\frac{|p|}{R}|w-p'|^2,\qquad |p|\ge1 .
```

Thus $`L\ge|x-p'|+|x-q'|`$ by using the argument on both arms.

## The length comparison

Write $`h=|p'-q'|\ge D`$ and $`s_h=\sqrt{R^2-h^2/4}`$, the distance from the centre to the chord line. The distance from $`x`$ to that line is at least $`(s_h-1)_+`$. By reflection across the line and the triangle inequality,

```math
L^2\ge h^2+4(s_h-1)_+^2\ge D^2+4(s_D-1)_+^2.
```

For the last step the expression in $`h`$ is increasing. Where $`s_h>1`$ it equals $`4R^2+4-8s_h`$, and elsewhere it is $`h^2`$.

We show $`L>5D/3-2`$, contradicting (2). This is immediate for $`D<3`$ since $`L\ge D`$. For $`D\ge3`$ we have $`s_D=\sqrt{3D^2/4-2D+1}>1`$. It suffices to show

```math
11D^2-12D+36>72s_D .
```

The difference of the squares of the two sides is

```math
P(D)=121D^4-264D^3-2952D^2+9504D-3888.
```

On $`D\ge3`$ its second derivative is increasing and at least $`2412`$. Since $`P(7/2)=841/16`$ and $`P'(7/2)=-221/2`$, a positive quadratic lower bound is

```math
P(D)\ge \frac{841}{16}-\frac{221}{2}(D-7/2)+1206(D-7/2)^2>0.
```

This proves the claim. For the assertion about a proper line, exhaust the line by compact subarcs containing a fixed point. The two endpoints escape every bounded ball while the distance to each subarc stays bounded. The claim precludes any point of $`X`$ off the line.

This does not exclude compact or totally disconnected components.
