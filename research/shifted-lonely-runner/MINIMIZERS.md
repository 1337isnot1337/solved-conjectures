# All minimizers of the shifted lonely runner problem by finite recursion

[Zhang, Question 8.5](https://arxiv.org/abs/2608.13599v3) · [Source comparison and audit](MINIMIZER-AUDIT.md) · [Examples and checks](check_minimizers.py) · [Issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110)

## Result

Write $`\mathbb T=\mathbb R/\mathbb Z`$, let $`\|y\|`$ denote distance to the nearest integer and put

```math
 F(y)=\min_{1\le i\le n}\|y_i\|,\qquad
 G(v)=\min_{s\in\mathbb T^n}\max_{t\in\mathbb T} F(s+tv),\qquad
 \Gamma(n)=\inf_v G(v).
```

Zhang takes $v$ over ordered tuples of distinct positive integers. Write $G(v)$ for his $\gamma_{\min}(v)$. We start with an infimum so that attainment is part of the conclusion.

**Theorem.** The recursion below takes any positive integer $n$ as input. It terminates and returns a rational number $g$ and a finite list of rational linear subspaces $`S_1,\ldots,S_b\subseteq\mathbb R^n`$ given by equations. We have $g=\Gamma(n)$, and for distinct positive integer speeds,

```math
 G(v)=\Gamma(n)\quad\Longleftrightarrow\quad
 v\in S_1\cup\cdots\cup S_b.
```

At least one such tuple exists. For each input tuple the recursion also gives a procedure to list **all** its optimal shifts as a finite union of rational polytopes modulo one. For $n\ge2$, every space on the speed list has dimension $k$ satisfying

```math
 4k\le 2n+4-\frac1{\Gamma(n)}\le n+3.
```

In particular the procedure decides whether the primitive minimizers are finite in number, and lists them in that case. Primitive means that the speeds have greatest common divisor one.

This answers the minimizer question by an algorithmic classification. The recursion can be very large. The [strict covers](ANCHORS.md) address the other part of Question 8.5. This proof does not evaluate $\Gamma(n)$ in all the remaining sizes or establish the strict inequality in all of them.

The main difficulty is **equality**. A sufficiently dense line approximates the maximum on its parent torus. An approximation alone allows every line under consideration to fall just below that maximum. The test below decides whether strict improvement requires a bounded integer relation, or whether one can construct a strict improvement outside any prescribed finite collection of proper subspaces.

## 1. The quantity at a node

Allow signed integer tuples with every coordinate nonzero and no two equal up to sign. Call them admissible. Changing signs preserves $G$, since the same signs can be changed in the shifts. Multiplication of all speeds by a positive integer preserves $G$ by surjectivity of multiplication on $\mathbb T$. Hence $G$ makes sense on admissible rational directions after clearing denominators.

At a node, take a rational linear subspace $S$ of dimension $k$ containing an admissible direction. This is an effective test. Discard $S$ if it lies in a hyperplane $v_i=0$ or $v_i=\pm v_j$ for distinct $i,j$. Otherwise the finitely many forbidden hyperplanes cannot exhaust its rational points. Write $S$ as the column space of an integer matrix $A$ of full column rank, with rows $a_i$. Every rational direction in $S$ is represented by $Ab$ for some $`b\in\mathbb Z^k\setminus\{0\}`$. Define

```math
 M(s)=\max_{x\in\mathbb T^k} F(s+Ax),\qquad
 \lambda=\min_{s\in\mathbb T^n} M(s).
```

All extrema exist by compactness and continuity. Each row is nonzero, so at fixed $s$ the finitely many zero sets $s_i+a_i x=0$ in $\mathbb T$ have Haar measure zero in $\mathbb T^k$. Thus $M(s)>0$ everywhere and $\lambda>0$. Restriction to $x=tb$ gives $G(Ab)\le\lambda$ for every admissible $Ab$. For $k=1$ equality holds on the whole node.

**Exact computation at a node.** Use closed unit cubes as representatives of the tori. For $`0\le r\le1/2`$, the condition $F(s+Ax)\ge r$ says

```math
 m_i+r\le a_i x+s_i\le m_i+1-r \qquad (1\le i\le n)
```

for some integer vector $m$. It suffices to use $`|m_i|\le 1+\sum_j |A_{ij}|`$. Thus $M(s)\ge r$ is an existential real linear formula with rational coefficients and a finite disjunction. The values of $r$ for which this holds for all $s$ form $`[0,\lambda]`$. Elimination of real variables gives the rational endpoint. Explicitly, put Boolean combinations into disjunctive normal form, eliminate an existential variable by comparing every lower bound with every upper bound, carrying strictness if either bound is strict, and use complementation for universal quantifiers.

Applying the same procedure to a single column $v$ gives $G(v)$. To recover all its minimizing shifts, exclude the shifts for which there exists $t$ with all distances strictly greater than $G(v)$. The resulting union of rational linear cells is closed in the cube by continuity. Taking the closure of each nonempty cell therefore gives exactly the desired polytopes.

## 2. A finite test for density

Use sup distance modulo one on the parameter torus. Given rational $`0\lt\eta\lt 1/2`$, find a positive integer $L$ with

```math
 (1-4\eta^2)^L\lt (2L+1)^{-k}.
```

This terminates by exponential decay. If the line $tb$ misses an open box of radius $\eta$ about any point, then

```math
 h b=0\quad\text{for some }h\in\mathbb Z^{1\times k},
 \qquad 0\lt\|h\|_\infty\le L.
```

Indeed the trigonometric polynomial $`\prod_j\cos^{2L}(\pi x_j)`$ has frequencies in this range together with zero. Its constant coefficient is $`(\binom{2L}{L}/4^L)^k\ge (2L+1)^{-k}`$, by the largest binomial coefficient. In the absence of such a relation the average of every translate on the line equals the constant coefficient. Center the polynomial on the missed box. At each point of the line, one factor is at most $`(1-4\eta^2)^L`$, since $`|\sin\pi u|\ge2\|u\|`$. This is a contradiction.

Call a line meeting every such box $\eta$-dense. With $`C=\max_i\sum_j|A_{ij}|`$, an $\eta$-dense line satisfies

```math
 \lambda-C\eta\le G(Ab)\le\lambda.
```

For every shift, approximate a maximizing point by a point on the line and use the Lipschitz bound, then minimize over shifts. This already reduces the search to finitely many proper hyperplanes once **any** value strictly below $\lambda$ is known.

## 3. Which contacts persist?

Assume $k\ge2$. Fix $r=\lambda$ in the inequalities from Section 1. For the same finite list of $m$, define

```math
 P_m(s)=\{x\in\mathbb R^k:
 m_i+\lambda\le a_i x+s_i\le m_i+1-\lambda
 \text{ for every }i\}.
```

Here $x$ ranges over the whole vector space. The images modulo one of these polytopes form exactly the set $F(s+Ax)\ge\lambda$. The list includes a representative for every point by the cube bound in Section 1, and every additional lift still satisfies the distance inequalities. The polytopes are uniformly bounded over all shifts in the cube by injectivity of $A$ over the reals. This choice avoids introducing artificial faces at the walls of the parameter cube.

For each $m$ the shifts in the cube with $`P_m(s)\ne\varnothing`$ form a closed rational polytope, by projection. Take all their defining hyperplanes and the walls of the shift cube. Their arrangement partitions the cube into finitely many relatively open cells, **including all boundary cells**. The list $I$ of nonempty lifts is constant on a cell $D$. Its members remain nonempty on the whole closure of $D$.

For every cell $D$ and every vertex $p$ of its closure, examine the list

```math
 P_m(p),\qquad m\in I.
```

Keep only the indices from $D$, even when further polytopes are nonempty at $p$. Call the test at $(D,p)$ successful if at least one of the following holds.

1. Some listed polytope has dimension $k$.
2. The normals to the affine hulls of the listed polytopes of dimension $k-1$ span the full dual space.

Affine hulls, dimensions and normals are all obtainable by rational linear algebra on vertices. We can use primitive integer normals. A polytope of dimension $k-1$ will be called a patch. A patch contains an open relative box in its affine hull.

The restriction to $I$ matters. For example, with rows $(1,0),(2,0),(0,1)$ the parent value is $1/3$ by the two-speed calculation below. At zero shift the first coordinate of a contact can be $1/3$ or $2/3$. Giving just the second row a small positive shift eliminates the lift at $1/3$. The first row requires $x_1\ge1/3$ there, while the second would require $2x_1+s_2\le2/3$.

## 4. If every test succeeds

There is a computable $\eta>0$ such that $G(Ab)=\lambda$ for every admissible $\eta$-dense line.

First, for each test select either a full-dimensional member or $k$ patches with independent normals. Inside each selected member choose a rational relative interior point and a positive rational radius for which the sup box of that radius, intersected with the affine hull, lies in the member. One can use the average of the vertices and the slacks of the inequalities that are not identities on the affine hull.

Every shift $s$ in $D$ is a convex combination of at most $n+1$ vertices of its closure. Choose a vertex $p$ with coefficient $\theta\ge1/(n+1)$. For $m\in I$, choose one point of $P_m$ at each other vertex used. By the linear inequalities, their weighted sum plus $\theta P_m(p)$ lies in $P_m(s)$. Hence every selected box at this test persists with its orientation and with radius scaled by at least $1/(n+1)$. Take a common positive rational lower bound $\rho$ on the resulting radii over all tests.

For a choice of independent normals let $B$ have these normals as rows. For each $b\ne0$ some row $\nu$ has $`|\nu b|\ge c\|b\|_\infty`$ with $`c=1/\|B^{-1}\|_\infty`$ using the maximum absolute row sum. Let $H$ be the largest absolute row sum of $B$. Choose positive rational $\eta$ below $1/2$ and $\rho$, small enough for every such choice that

```math
 \eta(1+H/c)\lt\rho.
```

For a full-dimensional box, density suffices. For the selected patch with normal $\nu$, lift a point of the line within $\eta$ of its center $z$, obtaining $y$. Moving from $y$ by $`b\,\nu(z-y)/(\nu b)`$ puts the point in the patch hyperplane and costs at most $H\eta/c$ in sup norm. Thus the line meets the patch modulo one. This works for every $s$, so $G(Ab)\ge\lambda$ as claimed.

By Section 2 every strict improvement therefore lies in one of a computable finite list of proper hyperplanes in the parameter space.

## 5. If a test fails

We construct an admissible $Ab$ with $G(Ab)\lt\lambda$. We can require $b$ to avoid any prescribed finite list of proper rational linear subspaces.

Take a failed $(D,p)$. Every surviving piece has dimension at most $k-1$. The normals of all the patches have a common nonzero annihilator $`u\in\mathbb Z^k`$. Choose a row $a_j$ with $a_j u\ne0$, and a rational starting point $z$ in the parameter space with $a_jz+p_j=0$.

For each extra forbidden space take a nonzero rational linear form vanishing on it. Include also the rows $a_i$ and the forms $a_i\pm a_\ell$ for distinct indices. None is identically zero. Choose an integer $`w\in\ker a_j`$ such that

* $\nu w\ne0$ for each patch normal $\nu$,
* $f w\ne0$ for every listed form $f$ with $f u=0$.

This is possible. Every nonzero form killing $u$ restricts to a nonzero form on $\ker a_j$, since $u$ and this kernel together span the parameter space. Finitely many proper rational hyperplanes can be avoided by enumerating integer vectors in the kernel. Take $w$ nonzero.

Consider the line

```math
 z+t b,\qquad b=w+M u,
```

where $M$ is a positive integer to be chosen. A patch lies in some rational hyperplane $\nu x=d$ with integral $\nu$. An encounter modulo one requires

```math
 t\,\nu w\equiv d-\nu z\pmod1.
```

This gives finitely many rational times in a period, **independent of $M$**. Take $M$ a common multiple of their denominators. It can be made large enough that $f b\ne0$ for every listed form, since those with $f u\ne0$ exclude at most one value apiece. At every possible encounter time,

```math
 a_j(z+t b)+p_j=M t\,a_j u\in\mathbb Z.
```

This coordinate has distance zero, whereas membership in any contact polytope requires distance at least $\lambda>0$. The whole line misses all the patches.

The line and the projected patches are compact. A small change of the starting point preserves all these misses and can avoid the remaining pieces as well. Indeed, for a polytope $P$ of dimension at most $k-2$, the forbidden starting points belong modulo one to $`P-\mathbb R b`$. Its rational affine hull has dimension at most $k-1$, so its image lies in an affine torus hyperplane of measure zero. There are only finitely many such pieces. We may choose the perturbed starting point $z'$ rational.

Finally, keep this perturbed line and take $s$ in $D$ sufficiently near $p$. All lifts on $D$ have indices in $I$. If contacts persisted arbitrarily close to $p$, the uniform bound on the polytopes and compactness of the line would give a limiting contact at $p$ from some $m\in I$. This contradicts the construction. Thus

```math
 \max_t F(s+Az'+tAb)\lt\lambda.
```

The strict maximum bound follows from continuity on a compact circle. We can find rational choices by exact linear tests or enumeration, since the misses are open conditions on the starting point and then relatively open in $D$. Equivalently, after choosing $b$ we can simply compute $G(Ab)$ by Section 1. Allowing the shifts to vary is essential to both perturbations.

This proves the dichotomy. In particular the failed-test branch supplies strict improvements with arbitrarily dense lines, by including the short relations from Section 2 among the forbidden forms. Their values approach $\lambda$ from below.

## 6. The recursion

Start with $`S=\mathbb R^n`$. At each non-discarded node compute $\lambda$ as in Section 1.

1. If $k=1$, return $\lambda$ and the single space $S$.
2. If all tests succeed, use the $\eta$ of Section 4. If a test fails, construct $b_0$ as in Section 5, compute $g_0=G(Ab_0)$, and choose rational $`0\lt\eta\lt 1/2`$ with $C\eta\lt\lambda-g_0$.
3. For each nonzero integer row $h$ of sup norm at most $L$ from Section 2, recurse on $`A(\ker h)`$, discarding inadmissible subspaces. Repeated spaces need only be visited once.
4. Take the least of $\lambda$ and all returned child values. If it equals $\lambda$, return $\lambda$ and the single space $S$. Otherwise return that least value and all spaces from children attaining it.

Every call in step 3 decreases dimension. In the successful-test branch the children contain every strict improvement. In the failed-test branch the children contain every direction of value at most $g_0$, including $b_0$ in parameter coordinates. These facts and the upper bound $G(Ab)\le\lambda$ prove step 4 by induction. In particular, a tie at $\lambda$ means **all** admissible directions at the node minimize there. No limiting search over a sequence of successively better tuples is needed.

At the root restrict the returned union to positive admissible integer tuples. This restriction retains representatives of all signed minimizers up to coordinate signs, because taking absolute values preserves the optimum and the root recursion includes every minimizing direction. A rational space of dimension at least two containing an admissible direction contains infinitely many such rational directions up to scaling and signs, hence gives infinitely many primitive positive minimizers after taking absolute values. One-dimensional spaces give only finitely many, obtained by clearing denominators and dividing by the common divisor. This proves the classification and the finiteness test.

## 7. Dimension of a minimizing family

For $n\ge2$, we have $`1/(2n)\le\Gamma(n)\le1/(n+1)`$. For the lower bound, the union of the $n$ bad sets at radius $r$ has measure at most $2nr$ on the time circle. For the upper bound, among the $n+1$ points $0,t,\ldots,nt$ two have circular distance at most $1/(n+1)$. Take speeds $1,\ldots,n$ with zero shifts.

Write $g=\Gamma(n)$. The dimension inequality for $k=1$ follows from the lower bound. Consider an output space of dimension $k\ge2$. The recursion returns a whole space only at the parent value and the failed test would give a strict improvement. Thus $\lambda=g$ and every test succeeds.

Choose a minimizing shift $s$ on that torus. No $P_m(s)$ has interior. An interior point avoiding all boundary hyperplanes would give a strictly larger maximum. By interpolation from a vertex as in Section 4 there must be $k$ patches with independent normals. At a relative interior point of a patch every active inequality has normal parallel to the patch normal. There must be at least two distinct active rows. Otherwise an inward displacement makes every inequality strict, since $g\lt1/2$ and only one end of a single row interval can be active. We have therefore identified $k$ **disjoint pairs of parallel rows in independent directions**.

This alone yields

```math
 g\ \ge\ \frac{1}{2(n-2k+2)}.
```

To see it, take $`0\lt r\lt 1/[2(n-2k+2)]\le1/4`$ and any shifts. Call a coordinate good if its distance is greater than $r$. In the parameter torus let $E$ be the event that all $k$ pairs are good, and $E_{-j}$ the event with the $j$-th pair omitted. For each $j$ choose an integer direction $u_j$ killing the other pairs and nonzero on this pair. The $u_j$ form a basis over the reals. By averaging along $x+t u_j$, each row of the $j$-th pair is bad on a fraction $2r$ of the time, and the other pairs are fixed. Translation invariance gives

```math
 \Pr(E)\ge (1-4r)\Pr(E_{-j}).
```

The same argument adding pairs one by one gives $\Pr(E)>0$. For any remaining row $a_i$, choose $j$ with $a_i u_j\ne0$. On a line in that direction it is bad on a fraction $2r$, so

```math
 \Pr(E\text{ and row }i\text{ bad})
 \le 2r\Pr(E_{-j})
 \le \frac{2r}{1-4r}\Pr(E).
```

The sum over the $n-2k$ remaining rows is strictly below $\Pr(E)$. Thus there is a point good on all rows. Taking the limit in $r$ proves the bound. Rearranging and using $g\le1/(n+1)$ gives the two asserted inequalities.

For example, the [five-speed witness of Blanco, Criado and Santos](https://arxiv.org/abs/2603.24784v4) gives $`\Gamma(5)\le15/94\lt 1/6`$. Hence $4k\le14-94/15\lt8$. In particular only finitely many primitive five-speed tuples can attain the global minimum. This inference uses an upper bound and does not assume that the witness is globally optimal. The full classification at five speeds was already known. See [Aoireumhal’s five-speed theorem](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/proof.en.md) and the [source record](MINIMIZER-AUDIT.md).

## 8. Examples

For a primitive pair of positive speeds $a,b$, the line through a given shift is the fiber of $bx_1-ax_2$ modulo one. The normal is primitive. Its sup distance from the point $`(1/2,1/2)`$ equals

```math
 \frac{\|bs_1-as_2-(b-a)/2\|}{a+b}.
```

The numerator is a lower bound on $a+b$ times the distance, and moving the two coordinates equally in opposite directions realizes it. Since $F$ is one half minus the sup distance to that point, $G(a,b)=1/2-1/(2(a+b))$. Thus $\Gamma(2)=1/3$. Up to order and dilation the speeds are $(1,2)$ and the shifts satisfy $2s_1-s_2=0$ modulo one.

For the example in Section 3, the two-speed calculation gives the parent value $1/3$, as the third coordinate can be chosen independently. At zero shift the two surviving patches are vertical. In Section 5 take $u=(0,1)$, $w=(1,0)$, $z=0$ and $M=3q$ for any positive integer $q$. The resulting speeds $(1,2,3q)$ at zero shift have exact maximum $`q/(3q+1)`$. Indeed restrict by symmetry to $`0\le t\le1/2`$ and put $r=q/(3q+1)$. If the first two distances exceed $r$, then $`r\lt t\lt(1-r)/2`$. In this interval $`|3qt-q|\le r`$. At $t=r$ the minimum equals $r$. This exhibits the strict improvements approaching the parent value.

[Exact checks for these examples](check_minimizers.py) · [Scope, comparisons and audit](MINIMIZER-AUDIT.md)
