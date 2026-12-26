# A dimension-independent dyadic quadratic-fiber bound

Every represented fiber of an integral quadratic polynomial modulo $`2^a`$ has normalized measure at least $`2^{-3a}`$, independently of its number of variables. Linear and constant terms, as well as degenerate quadratic parts, are allowed.

This gives a probability input for the [dyadic compact Gram](dyadic-rallis-anchor.md#4-the-trace-lattice-range-and-the-remaining-compact-estimate). The separate [deep-type identity](dyadic-deep-compact-types.md) and [low-type continuation](dyadic-integral-compact-gap.md) use it to prove a compact gap for honest integral Weil actions. This probability lemma itself makes no compact-type or spectral assertion.

## 1. Statement and a Boolean counting fact

Let $`P\in\mathbb Z_2[x_1,\ldots,x_m]`$ have total degree at most two. If $`t\bmod2^a`$ is represented, normalized product Haar satisfies

```math
\Pr[P(x)=t\bmod2^a]\ge2^{-3a},\qquad a\ge0.
\tag{DP1}
```

We induct on $`a`$, with $`a=0`$ immediate. Allowing lower-degree terms is essential after an affine restriction.

A nonzero multilinear Boolean polynomial $`f`$ of degree at most $`d`$ in $`m`$ variables is nonzero at at least $`2^{m-d}`$ points. For $`d>m`$, positivity already gives this bound. Otherwise write $`f=f_0+x_mf_1`$. If $`f_1=0`$, double the induction bound for $`f_0`$. If $`f_1\ne0`$, it has degree at most $`d-1`$; at each assignment where $`f_1=1`$, exactly one choice of $`x_m`$ gives $`f=1`$. This supplies at least $`2^{(m-1)-(d-1)}`$ points. A nonzero constant starts the induction. We use this as

```math
f\ne0,\quad\deg f\le d
\quad\Longrightarrow\quad
\Pr_{\mathbb F_2^m}[f=1]\ge2^{-d}.
\tag{DP2}
```

Reducing a polynomial function to a multilinear one by $`x_i^2=x_i`$ cannot increase its degree.

## 2. A nonsingular residue supplies enough lifts

Differentiate $`P`$ as an ordinary polynomial first, then reduce its derivatives modulo two. Do not differentiate the multilinear Boolean reduction. Suppose a solution modulo two has a formal derivative
$`D_i=(\partial P/\partial x_i)\bmod2`$ equal to one.

On $`\mathbb F_2^m`$, the indicator

```math
f(x)=(1+P(x)+t)D_i(x)
```

is one exactly where $`P=t`$ and $`D_i=1`$. Its multilinear reduction is nonzero and has degree at most three. DP2 gives at least $`2^{m-3}`$ such nonsingular residues.

Each has exactly $`2^{m-1}`$ lifts at the next modulus for any next target digit. Indeed, for $`r\ge1`$,

```math
P(x_0+2^ry)
 =P(x_0)+2^r\sum_i
   \frac{\partial P}{\partial x_i}(x_0)y_i
   \pmod{2^{r+1}}.
```

At least one coefficient is odd, so the next digit imposes one nonzero linear equation. Iteration gives fiber measure at least

```math
2^{-3}2^{-(a-1)}=2^{-a-2}\ge2^{-3a}.
\tag{DP3}
```

This includes $`a=1`$. It suffices that some nonsingular residue exists; the originally chosen represented residue need not be that one.

## 3. A singular fiber needs at most two parity constraints

Suppose every solution of $`P=t\bmod2`$ is singular. Choose $`x_0\in\mathbb Z_2^m`$ representing $`t\bmod2^a`$ and put $`F(y)=P(x_0+y)-t`$. Its constant term is divisible by $`2^a`$, and its formal linear coefficients are even. Modulo two its quadratic part is

```math
q(y)=\sum_i A_iy_i^2+\sum_{i\lt j}B_{ij}y_iy_j.
```

Let $`B`$ be the alternating polar matrix, with off-diagonal entries $`B_{ij}`$ and zero diagonal, and let $`R=\ker B`$. Every zero of $`q`$ lies in $`R`$, since its formal gradient is $`By`$ and all zero residues are singular.

Assume $`B\ne0`$. The restriction of $`q`$ to $`R`$ is linear. If nonzero, choose $`u\notin R`$ and $`z\in R`$ with $`q(z)=q(u)`$. Then $`q(u+z)=0`$ but $`B(u+z)=Bu\ne0`$, a contradiction. Hence $`q|_R=0`$, and $`q`$ descends to a nondegenerate quadratic form on $`\mathbb F_2^m/R`$ with only the origin as a zero.

A nondegenerate quadratic form over $`\mathbb F_2`$ of dimension at least four cannot have that property. Split its polar form into symplectic planes. Each plane has a vector of value one, since otherwise
$`q(e)+q(f)+q(e+f)=B(e,f)=1`$ fails.
The sum of value-one vectors from two orthogonal planes is a nonzero zero. Consequently

```math
B\ne0\quad\Longrightarrow\quad
\mathrm{rank}(B)=2,\qquad q^{-1}(0)=R.
\tag{DP4}
```

If $`B=0`$, the function $`q`$ is the linear functional $`\sum_iA_iy_i`$; its zero fiber is a hyperplane or all space. Thus in every singular case the zero fiber is a linear space of codimension $`c\le2`$.

Choose a basis of this space, extend it over $`\mathbb F_2`$, and lift the basis matrix to $`U\in\mathrm{GL}_m(\mathbb Z_2)`$. Its full inverse image is parameterized by

```math
y=U\,\mathrm{diag}(1,\ldots,1,2,\ldots,2)z,
```

with exactly $`c`$ doubled coordinates and Haar cost $`2^{-c}`$. After substitution, every coefficient of $`F`$ is even. The constant and formal linear coefficients already were even. Quadratic cross coefficients between free directions vanish modulo two because their polar pairing is zero; their diagonal coefficients are the zero values of $`q`$ on those basis vectors. Every term involving a doubled coordinate has an explicit factor two.

For $`B=0`$, the same argument applies on the kernel of its diagonal linear function; if that function is zero, impose no restriction. This proves coefficientwise evenness, rather than only even values. The distinction between formal derivatives and Boolean reduction is needed here.

## 4. Divide by two and close the induction

The polynomial

```math
P'(z)=
\frac{F(U\,\mathrm{diag}(1,\ldots,1,2,\ldots,2)z)}2
```

is integral of degree at most two. Its zero fiber modulo $`2^{a-1}`$ is represented: $`z=0`$ already works because $`x_0`$ represented $`t\bmod2^a`$. Induction on this affine residue space gives

```math
\begin{aligned}
 \Pr[P(x)=t\bmod2^a]
 &\ge2^{-c}2^{-3(a-1)}
 \\ &\ge2^{-2}2^{-3(a-1)}\ge2^{-3a}.
\end{aligned}\tag{DP5}
```

Together with DP3 this proves DP1 for all $`a,m`$, without nondegeneracy or a rank bound.

## 5. Finite quadratic two-groups and the remaining weight problem

Let $`D`$ be a finite quadratic two-group whose values lie in $`2^{-a}\mathbb Z_2/\mathbb Z_2`$. Choose cyclic generators $`e_i`$ of its underlying group, of orders $`2^{b_i}`$. Then

```math
q\left(\sum_i x_ie_i\right)
 =\sum_i x_i^2q(e_i)
   +\sum_{i\lt j}x_ix_jB(e_i,e_j).
```

Multiplying by $`2^a`$ gives an integral quadratic polynomial in coordinate lifts. As a function modulo $`2^a`$, it is periodic modulo each generator's order. Independent uniform $`\mathbb Z_2`$ coordinates therefore reduce to uniform counting on $`D`$.

Every nonempty exact-value fiber of $`q`$ has probability at least $`2^{-3a}`$ by DP1. A nonempty union of such fibers has the same lower bound. This is a dyadic analogue of the probability input in [GF4](general-odd-compact-frame-gap.md#2-a-lower-bound-for-every-represented-quadratic-fiber). The [honest deep-type weights](dyadic-deep-compact-types.md#3-actual-zero-vector-weights) are identified with such probabilities in a separate proof. Individually genuine factors and the mixed compact-frame comparison remain outside that identification.

## Written-proof review

The coordinating and three-flow researchers independently read and passed the full actual DP1--DP5 proof. They checked the Boolean support count, formal derivatives and lifting, radical zero-set classification, coefficientwise even affine restriction, Haar factor, induction, and finite quadratic-group corollary. The proof is self-contained and imports no external theorem.

The coordinating and three-flow researchers also independently read and passed the complete saved proof and its navigation changes. Exact saved-file hashes and local dependency targets were checked. No numerical test, compact spectral bound or global Mahler conclusion is claimed.
