# Simultaneous translates at every finite list of rational scales

**Update, 29 December 2026.** [Ziyu Neroli’s preprint](https://doi.org/10.5281/zenodo.25158089) gives a forcing extension with a singular continuum where the conclusion fails, even for a symmetric sum-free set. Together with the positive case for regular continuum, this gives independence relative to consistency of ZFC. The 15 December update at [Erdős Problem a Day](https://www.erdosproblemaday.com/day/949-sum-free-reals-yes-under-ch-lean-proof-checked) reports a rebuild of `E949.independence949`. The comparison of the encoded sentence with the informal question was done by hand.

The [26 December revision](https://zenodo.org/records/25646991/files/Q418-000-Two-Line.pdf#page=1) identifies the continuum in the negative model as $`\aleph_{\omega_1}`$ and credits ChatGPT 6.3 Astra with the mathematics and writing. The earlier rebuild report does not check this later release.

[Erdős 949](https://www.erdosproblems.com/949) · [Issue 950](https://github.com/1337isnot1337/solved-conjectures/issues/950) · [Review and scope](GRID-REVIEW.md)

**Partial theorem, 12 December 2026.** In a counterexample there would be a set of size continuum whose double, triple and every other member of any prescribed finite list of nonzero rational dilates all lie in the symmetric part of the forbidden set after separate fixed translations. This argument alone did not decide the question.

For a regular cardinal this sort of common choice of shifts would follow by pigeonholing in a small cover. That argument can fail at a singular cardinal. We give a different proof. It works for simultaneous rational linear forms, even with a requirement on their solutions along specified lines. No bounded partition relation is assumed.

## Statement

Let $`V`$ be a rational vector space of singular cardinality $`\kappa`$, let $`S\subset V`$ be sum-free including doubles, and write $`R=S\cap(-S)`$. A good set $`A`$ satisfies $`(A\cup(A+A))\cap S=\varnothing`$. For the original question take $`V=\mathbb R`$. The [regular case](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos949/regular-cardinal.md) is known.

**Theorem.** Suppose there is no good set of size $`\kappa`$. Fix $`n\ge1`$, any finite nonempty list of nonzero rational linear forms $`L_j`$ in $`n`$ variables and any finite set of nonzero directions $`D\subset\mathbb Q^n`$. We can choose fixed translations $`b_{j,t}\in V`$ for all dyadic $`0\lt t\le1`$ so that every finite subsystem of

```math
 t L_j(x)+b_{j,t}\in R
 \qquad (x\in V^n)
 \tag{1}
```

has a solution set of size $`\kappa`$ with the following additional property. For no infinite cardinal $`\rho\lt\kappa`$ can we cover this solution set by sets $`Z_v`$, one per $`v\in D`$, with

```math
 |\{u\in V:x+v u\in Z_v\}|\le\rho
 \qquad (x\in V^n,\ v\in D).
 \tag{2}
```

Here $`v u=(v_1u,\ldots,v_nu)`$. In particular for each specified direction there are individual lines with arbitrarily large numbers of solutions below $`\kappa`$. The translations work for all finite subsystems. We do not assert the existence of a solution to the infinite system.

For example, if some nonzero rational $`q`$ satisfies

```math
 |R\cap(q R+b)|\lt\kappa\qquad\text{for every }b\in V,
```

then there is a good set of size $`\kappa`$. Indeed apply (1) to $`x,qx`$ at $`t=1`$, then translate the first image into $`R`$. No uniform bound below $`\kappa`$ is required on the displayed intersection sizes. The same test works inside any full-dimensional rational subspace by restriction.

## 1. Sets with small fibers

Work in $`V^d`$ with a finite nonempty list $`B`$ of nonzero rational directions. For brevity call a set sparse if it has a cover as in (2) for $`B`$ and some infinite $`\rho\lt\kappa`$. Fixing the list of directions is important. Subsets, translates and finite unions of sparse sets are sparse. A union of $`\tau\lt\kappa`$ sets with the **same** bound $`\rho`$ is sparse with bound $`\max(\tau,\rho)`$. Every set of size below $`\kappa`$ is sparse.

The whole space is not sparse. Number the directions $`v_1,\ldots,v_m`$. For a proposed cover of bound $`\rho`$, take finite successive cardinal successors $`\lambda_i=\rho^{+i}`$ and choose $`T_i\subset V`$ of size $`\lambda_i`$ for $`1\le i\le m`$. They all lie below $`\kappa`$ since a singular cardinal is a limit cardinal. Consider

```math
 \sum_{i=1}^{m} v_i u_i,\qquad u_i\in T_i.
```

For each choice of the first $`m-1`$ entries at most $`\rho`$ choices of the last entry fall in $`Z_{v_m}`$. The total number of excluded last entries is smaller than $`\lambda_m`$. Choose one escaping for every earlier choice. Proceed backwards, keeping the later entries fixed, to escape the entire cover. Linear dependence of the directions causes no problem.

The [symmetric-part theorem](SYMMETRIC-PART.md) gives a subspace $`H`$ of size below $`\kappa`$ with $`V=R+H`$. Hence $`R^d`$ is not sparse. Otherwise the translates of its cover by $`H^d`$ would cover $`V^d`$ with a common bound before taking the union.

## 2. One midpoint operation

Suppose $`X\subset V^d`$ is not sparse. Let $`F,G`$ be rational affine forms with constants in $`V`$, both taking values in $`R`$ throughout $`X`$. Suppose some $`v\in B`$ gives the same nonzero coefficient for both forms along its lines, so

```math
 F(x+v u)=F(x)+p u,\qquad
 G(x+v u)=G(x)+p u,\qquad p\in\mathbb Q\setminus\{0\}.
```

Put $`M=(F+G)/2`$. Then for some **fixed** $`b\in V`$ the set $`X_b=\{x\in X:M(x)+b\in R\}`$ is not sparse.

Indeed $`M`$ is injective on each such line, and two points $`x,y`$ of $`X`$ on the same line satisfy

```math
 M(x)+M(y)=F(x)+G(y)\in R+R.
```

This holds because $`F-G`$ is constant along the line. The sum is outside $`S\cup(-S)`$ by sum-freeness in both signs, including when $`x=y`$.

Assume for contradiction that every $`X_b`$ is sparse with some bound $`\rho_b\lt\kappa`$. Write $`\mu=\mathop{\mathrm{cf}}(\kappa)`$. Choose increasing infinite cardinals $`\kappa_i\lt\kappa`$ cofinal in $`\kappa`$, indexed by $`i\lt\mu`$, and exhaust $`V`$ by increasing sets $`C_i`$ of size below $`\kappa`$. Put

```math
 J_i=\{b\in C_i:\rho_b\le\kappa_i\}.
```

These sets still exhaust $`V`$. Removing $`\bigcup_{b\in J_i}X_b`$ from $`X`$ leaves a set which is not sparse, by the common bound. In particular some line in direction $`v`$ contains at least $`\kappa_i`$ remaining points. Take exactly that many and let $`Y_i`$ be their images under $`M`$.

The sizes of $`Y_i`$ are unbounded in $`\kappa`$, with all internal pair sums outside $`S\cup(-S)`$. By [Section 2 of the symmetric-part argument](SYMMETRIC-PART.md#2-keeping-both-signs-and-fixing-the-center), some fixed $`b`$ makes the sizes of $`Y_i\cap(R-b)`$ unbounded. But $`b\in J_i`$ eventually, making this intersection empty from then on. Earlier sizes are bounded since the cardinals are increasing. This contradiction proves the operation.

## 3. A cube of coefficients

Choose a power of two $`d\ge\max(2,n)`$. Take for $`B`$ the coordinate directions, all sign vectors in $`\{-1,1\}^d`$ and the vectors of $`D`$ padded by zeros. We construct affine forms with values in $`R`$ by successively restricting a set which is not sparse, starting with $`R^d`$. Each new form has the average of the two input coefficient vectors and some fixed constant by Section 2. Every finite stage retains all earlier forms.

First obtain all vertices of the cube $`[-1/d,1/d]^d`$. For each sign vector $`\varepsilon`$ start with the forms $`\varepsilon_j x_j`$, available by symmetry. Average in pairs in a balanced binary tree. Along the direction $`\varepsilon`$ all the forms have coefficient one at every stage, so every operation is allowed. The final vector is $`\varepsilon/d`$.

We can now obtain each nonzero dyadic vector in this cube. For a target vector choose one coordinate where the target is nonzero. Set this coordinate first, keeping all choices of signs at the other coordinates. On each edge the two endpoints have a common nonzero coefficient on another coordinate since $`d\ge2`$. Binary subdivision of that edge uses the corresponding coordinate direction. The desired fraction along the edge is dyadic since $`d`$ is a power of two. Once this first coordinate is set, all further subdivisions can use its direction. Setting the remaining coordinates one at a time produces the target in finitely many steps. Zero as a whole is never needed.

Enumerate the nonzero dyadic vectors in the cube and concatenate these finite constructions, keeping one chosen affine form for each vector. For every finite collection of chosen forms their common solution set contains the set retained at some finite stage. It is therefore not sparse. This argument makes no passage to an intersection of infinitely many retained sets.

## 4. Returning to the required forms

Choose a positive rational $`a`$ making all the coefficient vectors of $`a L_j`$, padded by zeros, dyadic and in the cube. One can multiply by a common denominator and divide by a sufficiently large power of two. All vectors for $`a t L_j`$ are then in the constructed list. Project onto the first $`n`$ variables and multiply those variables by $`a`$. Their images satisfy (1) with the chosen constants.

Any cover of a finite subsystem's solution set as in (2) pulls back to a cover of the retained set in the padded directions with the same bound, since the line parameter changes by the bijection $`u\mapsto a u`$. Even when $`D`$ is empty, a projection image of size below $`\kappa`$ would give a small bound on each line in the first coordinate direction. This proves both conclusions.

The new restriction concerns simultaneous **fixed translations**. They may differ between scales. In particular it gives no common translation inside all the dilations, which would interact much more directly with sum-freeness.
