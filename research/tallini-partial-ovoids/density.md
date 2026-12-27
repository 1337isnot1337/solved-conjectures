# A gap of order at least $`q^{3/2}`$ for symplectic partial ovoids

**Theorem.** For every odd prime power $`q\ge10^6`$, a set of pairwise nonorthogonal points of $`W(3,q)`$ has size at most

```math
 q^2+1-\frac{q^{3/2}}{1000}.
```

This is a partial result on [Anil Kumar and Prajapati, Question 10.3](https://arxiv.org/pdf/1601.04133v3#page=27), tracked in [issue 3100](https://github.com/1337isnot1337/solved-conjectures/issues/3100). The estimate allows the limiting density to be one. It also gives the same upper bound for partial spreads of the dual parabolic quadric $`Q(4,q)`$.

We use the projection estimates and the matching of two pencils from the [earlier proof of a gap of order at least $`q^{5/4}`$](https://github.com/1337isnot1337/solved-conjectures/blob/555fcde9793f54d4903abe708f7f5a0ebd2a428a/results/tallini-partial-ovoids/global-gap.md). The new ingredient is the [conic theorem for simple points](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tallini-partial-ovoids/simple-points.md). It tolerates a linear number of nonsimple points in a plane section while keeping the tangent degree small.

## Polar sections

Let $`O`$ be the chosen set of size $`n=q^2+1-b`$. Counting the totally isotropic lines through its points gives $`b\ge0`$, since every point is on $`q+1`$ such lines and the total number of such lines is $`(q^2+1)(q+1)`$. Suppose $`b<q^{3/2}/1000`$. For every point $`z`$ outside $`O`$ let

```math
 S_z=(O\cap z^\perp)\cup\{z\},\qquad
 D_z=q+2-|S_z|,\qquad
 h_z=\sum_{\substack{L\subset z^\perp\\ k_L\ge3}}\binom{k_L-1}{2},
 \qquad k_L=|L\cap O|.
```

Here all projective lines in the plane enter the sum. Each of the $`q+1`$ lines in that plane through $`z`$ is totally isotropic, so $`D_z\ge0`$ and $`z`$ is a simple point of $`S_z`$. The number of nonsimple points is at most $`3h_z`$, since $`k\le3\binom{k-1}{2}`$ for $`k\ge3`$.

Write $`S=\sum_{z\notin O}D_z^2`$ and $`H=\sum_{z\notin O}h_z`$. The deficit count and the last inequality in “Sections with many collinear points” in the earlier proof give

```math
 S=(q+1)b(2q+b),\qquad
 (1-16b/q^2)H\le55S .
```

Both inequalities precede the use of the asymptotic hypothesis there. In particular the second follows from $`H\ge2(H-27S)-16bH/q^2-S`$ by rearranging. For our range,

```math
 S\le (1+1/q)\left(\frac{2}{1000\sqrt q}+\frac{1}{10^6}\right)q^4
     \le4\cdot10^{-6}q^4,\qquad H\le56 S .
```

Call $`z`$ good if $`D_z\le\sqrt q/12`$ and $`h_z\le q/64`$. The number of outside points failing either test is at most

```math
 144S/q+64H/q < q^3/50 .
```

There are at least $`q^3`$ outside points. For every good $`z`$ there are at least $`q+2-\sqrt q/12-3q/64\ge15q/16`$ simple points of $`S_z`$. By the plane theorem, they all lie on a nonsingular conic $`C_z`$ in $`z^\perp`$. Retain just those simple points, including $`z`$. At most $`1+q/16`$ points of $`C_z`$ are omitted.

## Two pencils

For each good $`z`$ and retained $`p\ne z`$ record the totally isotropic line $`zp`$. The number of records is at least $`(49q^3/50)(15q/16-1)`$, greater than $`n(q+1)`$, the number of such lines meeting $`O`$. Two records use the same line $`\ell`$. They have distinct centres $`z,w`$ and the same point $`p\in O`$. This line cuts the two conics in $`\{z,p\}`$ and $`\{w,p\}`$, respectively.

As in the earlier proof, the alternating form gives a perfect pairing between $`z^\perp/\langle w\rangle`$ and $`w^\perp/\langle z\rangle`$. Perpendicularity matches the pencil at $`w`$ in $`z^\perp`$ projectively to the pencil at $`z`$ in $`w^\perp`$, fixing $`\ell`$. Points on matched lines are perpendicular across the two lines. Use a common pencil coordinate with $`\ell`$ at infinity. Each centre of projection is outside the conic being projected. In coordinates with that centre at $`(1,0,0)`$, a conic has equation

```math
 aT^2+L(X,Y)T+Q(X,Y)=0,\qquad a\ne0 .
```

The binary quadratic $`L^2-4aQ`$ is nonsingular and takes a nonzero square value at infinity. Thus the two tests for a secant are that monic squarefree quadratics $`f,g`$ in the finite pencil coordinate take nonzero square values.

For clarity we make the common-secant estimate explicit. With $`\chi`$ the quadratic character extended by zero, each sum of $`\chi(f)`$ or $`\chi(g)`$ is $`-1`$. Indeed completing the square gives the equation $`y^2=x^2-c`$ with $`c\ne0`$, which has $`q-1`$ solutions by factoring. If $`f\ne g`$ then $`fg`$ has a root of odd multiplicity, including when the two quadratics share one root. The plane curve $`y^2=f(x)g(x)`$ is therefore absolutely irreducible. Its projective closure has degree four and just one point at infinity. The [Aubry–Perret bound, equation (1.2)](https://aiezzi.it/documents/art4.pdf#page=1) gives $`\sum_x\chi(f(x)g(x))\ge-6\sqrt q`$. If $`f=g`$, the sum is nonnegative.

Expand $`(1+\chi(f))(1+\chi(g))/4`$, sum and discard at most four roots. At least

```math
 \frac{q-2-6\sqrt q}{4}-4 > 2(1+q/16)
```

finite parameters pass both tests. Each omitted conic point spoils at most one parameter. Hence some matched pair contains retained points on both lines. Neither retained point is a section centre, since the parameter is finite. The lines meet the common line of the two planes at different points, so these are distinct members of $`O`$. They are perpendicular, a contradiction.
