# Every column can fail the minimum Fischer norm test

**Obstruction to an induction for [Gyires's problem](https://github.com/1337isnot1337/solved-conjectures/issues/56), 12 December 2026.** [Goyal's November 1 manuscript](https://github.com/dvgyl/math-and-theory/blob/8f1442ce2683f482365437b1ab0910f1e9a2a0d9/papers/mathematics/gyires/paper.tex#L6277-L6399) shows that averaging the minimum Fischer norms of the singleton deletions does not suffice. It explicitly leaves open the corresponding maximum over columns. We show that even this maximum can be exponentially too small. The examples can be strictly positive, symmetric and positive semidefinite, with any prescribed second singular value in $`(0,1)`$.

## Statement and first reduction

For $`p(x)=\prod_i(Ax)_i`$ with $`A`$ doubly stochastic of order $`n`$, put $`q_j=[x_j^1]p`$ and $`g_n=(1-1/n)^{n-1}`$. For a polynomial $`f`$ in its own variables write

```math
 N(f)=\sum_\alpha \alpha! |f_\alpha|^2,\qquad
 C_F(f)=\inf_{D\gt0}\frac{N(f(Dx))}{(\det D)^2}
```

where $`D`$ is diagonal. The test in question asks whether $`\max_j C_F(q_j)\ge g_n N(p)`$. In fact

```math
 \max_j C_F(q_j)\le C_F(p)\le N(p).
 \tag{1}
```

For a fixed $`D`$, keeping just terms with $`\alpha_j=1`$ in the scaled parent norm cancels the $`j`$th squared diagonal factor in its denominator. The remaining ratio is at least $`C_F(q_j)`$. This proves (1) by taking the infimum. The same comparison works when extracting one copy of each variable in any subset.

We will make $`C_F(p)/N(p)`$ exponentially small in $`n`$. The issue is that the coefficient distribution of $`p`$ has mean $`\mathbf1`$, but the distribution with weights $`\alpha!p_\alpha^2`$ can have a different mean. Minimizing the latter norm can therefore reduce the contribution even from variables far from the deletion.

The example does **not** disprove [McBee's Conjecture 5.2](https://hexagonmath.org/pdf/2612.00116v1#page=7), which chooses the scaling to balance the first distribution of the child. Nor does it refute Gyires. Indeed our matrices are positive semidefinite contractions, so $`A^2\preceq A`$ implies $`\mathrm{per}(A^2)\le\mathrm{per}(A)`$ by testing the tensor powers on the symmetric product of the unit vectors. The strict van der Waerden bound away from the uniform matrix then gives both Gram inequalities.

## Construction

Let $`m\ge2`$, $`n=3m`$, $`0\lt t\le1`$, and let $`J_n`$ be uniform. Write

```math
 B=\frac13\begin{pmatrix}2&1&0\\1&1&1\\0&1&2\end{pmatrix},\quad
 A=(1-t)J_n+t(I_m\otimes B).
```

The eigenvalues of $`B`$ are $`1,2/3,0`$. Thus $`A`$ is symmetric positive semidefinite and doubly stochastic, with second singular value $`t`$ coming from block constants of sum zero. All entries are at least $`(1-t)/n`$.

Take $`0\le\delta\lt1`$ and $`D^2=I_m\otimes\mathrm{diag}(1-\delta,1+2\delta,1-\delta)`$. Then $`(\det D)^2=d_\delta^m`$ for $`d_\delta=(1-\delta)^2(1+2\delta)`$. Since $`B(-1,2,-1)^t=0`$, the uniform terms in $`A D^2 A^t`$ are unchanged. Multiplication gives

```math
 A D^2 A^t=(1-t^2)J_n
 +t^2 I_m\otimes\left(J_3+\frac{2(1-\delta)}9 vv^t\right),
 \qquad v=(1,0,-1)^t .
 \tag{2}
```

## Evaluation

Use independent standard complex Gaussians (density $`e^{-|z|^2}/\pi`$). The Fischer norm $`N(p(Dx))`$ equals the expectation of the product of squared moduli of a complex Gaussian vector of covariance (2), by monomial integration. The common Gaussian summand is $`\sqrt{(1-t^2)/n}\,g_0`$. Condition on it and write $`y`$ for its squared modulus. After a common rotation, each block is an independent copy of $`(U+V,U,U-V)`$ where

```math
 U=\sqrt y+\sqrt b\,g,\qquad
 V=\frac{t\sqrt{2(1-\delta)}}3 h,\qquad b=t^2/3
```

with $`g,h`$ independent. Circular symmetry gives $`\mathbb E V^2=0`$ and $`\mathbb E|h|^4=2`$. The conditional contribution per block is

```math
 \begin{aligned}
 H_\delta(y)&=\mathbb E|U^3-UV^2|^2
 \\ &=y^3+9by^2+18b^2y+6b^3+
 \frac{8t^4}{81}(1-\delta)^2(y+b).
 \end{aligned}
 \tag{3}
```

At $`t=1`$ we get $`N(p(Dx))=H_\delta(0)^m`$. For instance with $`\delta=1/24`$ the ratio $`H_\delta(0)/(d_\delta H_0(0))=212016/213187\lt1`$. These direct sums already give exponential decay.

## The strictly positive case

Fix any $`0\lt t\lt1`$. Put $`a=3/(1-t^2)`$. The conditional variable $`y`$ is exponential of rate $`am`$. Thus

```math
 N(p(Dx))=am\int_0^\infty
 \big(e^{-a y}H_\delta(y)\big)^m\,dy.
 \tag{4}
```

Let $`M_\delta=\max_{y\ge0} e^{-ay}H_\delta(y)`$. Taking $`m`$th roots of (4) gives the limit $`M_\delta`$. Indeed bound the integrand by $`M_\delta^{m-1}e^{-ay}H_\delta(y)`$ from above and integrate over a short interval around a maximum from below.

For some fixed sufficiently small $`\delta\gt0`$ we have $`M_\delta\lt d_\delta M_0`$. To see this choose $`L`$ so large that $`e^{-ay}H_0(y)\lt M_0/2`$ for $`y\ge L`$. The same tail bound holds for $`H_\delta`$. On $`[0,L]`$ formula (3) gives

```math
 e^{-ay}(H_0(y)-H_\delta(y))
 \ge e^{-aL}\frac{8t^4 b}{81}\,\delta .
```

This linear loss dominates $`(1-d_\delta)M_0=(3\delta^2-2\delta^3)M_0`$ for small positive $`\delta`$, when also $`d_\delta\gt1/2`$. Therefore

```math
 \limsup_{m\to\infty}
 \left(\frac{\max_j C_F(q_j)}{N(p)}\right)^{1/m}
 \le\frac{M_\delta}{d_\delta M_0}\lt1.
```

Since $`g_n\gt1/e`$ by $`\log(1+1/(n-1))\lt1/(n-1)`$, every column eventually fails the test. In particular one can take $`t=1/4`$ within the [uniform operator theorem](README.md).

## A finite example and scope

Take $`m=200`$, $`t=9/10`$, $`\delta=1/24`$. Here $`n=600`$ and the smallest entry is $`1/6000`$. The [exact script](check_minimum.py) gives

```math
 \frac{N(p(Dx))}{d_\delta^{200}N(p)}\lt\frac{17}{50}\lt\frac1e .
```

It expands $`H_\delta(y)^{200}`$ and replaces each $`y^k`$ by $`k!/(am)^k`$ in (4), doing the same at zero tilt. It also compares the moment method to direct permanent computations on smaller matrices. The limiting argument is independent of these checks.

This is an obstruction within the [ongoing Gyires investigation](AUDIT.md). An additional search for Gyires, deletion, minimum norm, maximum-column and Fischer norm in web results, GitHub, DataCite, Palomar and Hexagon turned up Goyal's average obstruction and no earlier answer to this particular test. No independent review or Lean verification.
