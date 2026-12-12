# A force inequality for the Vandermonde product

For $n\ge2$ distinct points $x_1,\ldots,x_n$ in the complex plane write

```math
 N=\binom n2,\qquad
 P(x)=\prod_{i\lt j}(x_i-x_j),\qquad
 D(x)=|P(x)|^{1/N},\qquad
 f_i(x)=\frac1N\sum_{j\ne i}\frac1{x_i-x_j}.
```

Represent a planar force by a complex covector. Its value on a displacement $v$ is $`\Re(f_i v)`$. The identities we will use are

```math
 \sum_i f_i=0,\qquad
 \sum_i x_i f_i=1,\qquad
 \frac1N\,\frac{dP}{P}=\sum_i f_i\,dx_i.
```

**Theorem.** For every such configuration,

```math
 D(x)\sum_i |f_i(x)|\ \ge\ \frac12 .
```

The constant is sharp uniformly in $n$. We minimize the left side over *all* tuples of a fixed size. Varying the forces at a minimizer puts the points in a disk with every nonzero force normal to its boundary. An integral estimate then gives the constant. The [application to disk covers](EXTREMAL.md) leaves the multi-disk case of Erdős 509 open.

## 1. Compactness and variation of the forces

Translate to the complex hyperplane $`T=\{x\in\mathbb C^n:\sum x_i=0\}`$. Write $U$ for the open subset of distinct tuples there. The rational map $f:U\to T$ is holomorphic.

**Bounded forces prevent collisions for fixed $n$.** Otherwise, along a sequence with bounded forces let the smallest distance $d$ tend to zero. Pass to a subsequence with a fixed closest pair and subtract the first member of that pair from every point. Divide by $d$ and pass to limits on the sphere. The indices $I$ with finite limits $y_i$ include the pair. Their limits are distinct. Taking limits of $Nd f_i$ gives

```math
 0=\sum_{j\in I,\ j\ne i}\frac1{y_i-y_j}\qquad(i\in I).
```

Multiplying by $y_i$ and summing gives $`0=\binom{|I|}{2}`$, a contradiction.

Under multiplication of all coordinates by $a\ne0$, the forces are divided by $a$ and $D$ is multiplied by $|a|$. Normalize $D=1$. In a minimizing sequence all distances are now bounded below, hence also above by the product constraint. Centering bounds the points. A minimum is attained in $U$.

**Local lifting.** Given $x\in U$ and a nonzero vector $h\in T$, there is a holomorphic arc $X(t)$ through $x$ in $U$ and an integer $k\ge1$ such that

```math
 f(X(t))=f(x)+t^k h .
```

We justify this even when the derivative of $f$ has a kernel. All arcs below are defined on a neighborhood of zero.

We use two standard local facts. Fewer than $d$ holomorphic equations in $d$ complex variables cannot have an isolated common zero, by the [dimension theorem, (1.5)](https://api.pageplace.de/preview/DT0400.9780511892141_A24404878/preview-9780511892141_A24404878.pdf#page=18). At a nonisolated point of a complex algebraic set there is a nonconstant holomorphic arc in the set through that point. Indeed, apply the [real curve selection lemma](https://www.jstor.org/stable/j.ctt1bd6kvv) to the set with the point removed. Complexify the real analytic parametrization at its endpoint, coordinate by coordinate. The complex polynomial equations still hold by the identity theorem. This applies locally to our rational equations after clearing denominators that are nonzero at the point.

First, for fixed $a\in T$ and $b\ne0$ the set in $U$ given by $f=a$ and $P=b$ is compact by the distance bounds. It is finite. Otherwise its set of accumulation points would be nonempty and compact. At a point of maximum Euclidean norm in that latter set, take a nonconstant holomorphic arc in the original set. Every point of the arc is an accumulation point. This contradicts the maximum principle for the squared norm, whose Laplacian on an arc is four times the sum of squared moduli of the coordinate derivatives.

Next, every point of the fiber $f=a$ is isolated in that fiber. If there were a nonconstant holomorphic arc in the fiber then $`\sum a_i X_i=1`$ along it. Thus $`dP/(NP)=\sum a_i\,dX_i=0`$ and the arc would be in one of the finite sets just considered.

Finally the condition $`f(X)-f(x)\in\mathbb C h`$ consists of $n-2$ equations in the $n-1$ coordinates on $T$. There is a nonconstant holomorphic arc through $x$ satisfying these equations. On it $f(X)-f(x)=s(t)h$ with $s$ nonconstant since the fiber is discrete. Write $s(t)=t^k u(t)$ with $u(0)\ne0$. A local holomorphic $`k`$th root of $u$ and a change of parameter give the asserted lift.

## 2. The disk at a minimum

At a minimizer $x$ put $a=f(x)$ and $s=\sum_i|a_i|$. Along the lifted arc,

```math
 \frac{dP}{NP}=\sum_i f_i\,dX_i
       =-\sum_i X_i\,df_i
       =-k t^{k-1}\sum_i X_i h_i\,dt .
```

Integrate and take real parts along $t>0$. With the complex bilinear pairing $x\cdot h=\sum_i x_i h_i$ this gives

```math
 D(X(t))=D(x)\big(1-t^k\Re(x\cdot h)+o(t^k)\big).
```

Minimality and the triangle inequality imply

```math
 D(x)s\le D(X(t))\|a+t^k h\|_1
       \le D(X(t))(s+t^k\|h\|_1).
```

Consequently $`s\Re(x\cdot h)\le\|h\|_1`$. Rotating $h$ gives $`s|x\cdot h|\le\|h\|_1`$ on $T$. By complex Hahn–Banach, the functional $h\mapsto s x\cdot h$ on $T$ extends to a functional of norm at most one on $`\ell^1_n`$. Its coefficients must have the form

```math
 p_i=s x_i+b,\qquad |p_i|\le1 ,
```

since the annihilator of $T$ consists of constant vectors. Write $q_i=f_i(p)=a_i/s$. We have $`\sum|q_i|=1`$ and $`\sum p_i q_i=1`$. Equality in both triangle inequalities gives

```math
 q_i\ne0\quad\Longrightarrow\quad
 |p_i|=1,\qquad q_i=|q_i|\overline{p_i}.
```

It remains to show $`D(p)=sD(x)\ge1/2`$.

## 3. The cross terms in the Dirichlet integral

Put $u_i(z)=1/(z-p_i)$ and

```math
 S(z)=\sum_i\frac{q_i}{z-p_i}
     =\frac1N\sum_{i\lt j}u_i(z)u_j(z).
```

The equality follows by combining the two terms for each unordered pair. The elementary inequality

```math
 \left|\left(\sum_i u_i\right)^2-\sum_i u_i^2\right|
 \ge \left|\sum_i u_i\right|^2-\sum_i |u_i|^2
```

yields $`|S|\ge N^{-1}\sum_{i\lt j}\Re(u_i\overline{u_j})`$. The diagonal singularities have disappeared on both sides. For distinct $p_i,p_j$ the real part on the right is the scalar product of the gradients of $`\log|z-p_i|`$ and $`\log|z-p_j|`$. With planar area $dA$, Green's identity gives

```math
 \frac1{2\pi}\int_{|z|\lt R}\Re(u_i\overline{u_j})\,dA
   =\log R-\log |p_i-p_j|+o(1)
   \qquad(R\to\infty).
```

Indeed, integrate the first logarithm against the outward normal derivative of the second on the boundary after deleting small disks at both points. The inner circle at $p_j$ supplies the negative logarithm, the one at $p_i$ tends to zero, and the outer circle contributes $`\log R+o(1)`$. Thus

```math
 \frac1{2\pi}\int_{|z|\lt R}|S(z)|\,dA\ge \log R-\log D(p)+o(1).
```

## 4. A circular mean comparison

Let $\lambda_i=|q_i|$, omitting zero weights. These weights sum to one, their points lie on the unit circle and $`\sum\lambda_i p_i=0`$ by force balance. Hence

```math
 S(z)=\frac1z\sum_i\frac{\lambda_i}{z-p_i},\qquad
 F(w)=\sum_i\frac{\lambda_i}{1-p_i w},\qquad h(w)=1-1/F(w).
```

In the unit disk the real part of $F$ exceeds $1/2$, so $|h|\lt1$. Since $F(0)=1$ and $F'(0)=0$, Schwarz's lemma twice gives $|h(w)|\le|w|^2$.

For $0<\rho<1$ and either $b(v)=1/(1-v)$ or $b(v)=v/(1-v)$,

```math
 \int_0^{2\pi}|b(h(\rho e^{i\theta}))|\,d\theta
 \le \int_0^{2\pi}|b(\rho^2 e^{2i\theta})|\,d\theta .
```

To see this, majorize the subharmonic function $|b|$ by the harmonic extension of its boundary values on the disk of radius $\rho^2$. Compose the extension with $h$ and take its mean on the circle of radius $\rho$. Its value at zero is the right-hand mean.

For $|z|>1$ we have $z^2 S(z)=F(1/z)$. For $|z|<1$ we have $`z^2 S(z)=1-\overline{F(\bar z)}`$. Apply the two comparisons respectively, using $F=1/(1-h)$. The reference $h(w)=w^2$ corresponds to equal masses at $1,-1$. Thus on every circle centered at zero of radius different from one and zero, the mean of $|S|$ is bounded by that of $`1/|z^2-1|`$. Both functions are locally integrable. Integrating in the radius,

```math
 \frac1{2\pi}\int_{|z|\lt R}|S|\,dA
 \le \frac1{2\pi}\int_{|z|\lt R}\frac{dA(z)}{|z^2-1|}
 =\log(2R)+o(1).
```

The last equality uses $`z=(w+w^{-1})/2`$, which maps $|w|>1$ conformally onto the complement of the segment $[-1,1]$. The integrand becomes $`dA(w)/|w|^2`$ and the outer radial cutoff is $`2R+O(1/R)`$ uniformly in angle.

Comparison with Section 3 gives $D(p)\ge1/2$, proving the theorem.

## 5. Sharpness

On $[-1,1]$ choose a tuple maximizing $D$. It includes both endpoints since extending its range increases the product. At every other point the derivative in the real direction is zero, hence the force there is zero. The forces at $1,-1$ are $1/2,-1/2$ by the two sum identities. The maximal $D$ tends to the capacity of the segment, which is $1/2$. Thus the universal constant cannot increase.
