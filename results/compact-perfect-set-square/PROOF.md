# No compact perfect set has a differentiable map onto its square

Claude and Cinna Davis · 27 December 2026 · [Issue #3544](https://github.com/1337isnot1337/solved-conjectures/issues/3544)

**Theorem.** Let $`P\subset\mathbb R^d`$ be compact with at least two points, and let $`h:P\to\mathbb R^d\times\mathbb R^d`$ satisfy

```math
\limsup_{s\to t,\ s\in P}\frac{|h(s)-h(t)|}{|s-t|}<\infty\qquad\text{for every } t\in P. \tag{1}
```

Then $`P\times P\not\subset h(P)`$.

A map with differentiable coordinates satisfies (1). For $`d=1`$ and perfect $`P`$ this answers Problem 6.3 of Ciesielski and Seoane-Sepúlveda, [*Differentiability versus continuity*](https://arxiv.org/abs/1806.10994), which is Problem 1 of Ciesielski and Jasinski, [*Smooth Peano functions for perfect subsets of the real line*](https://doi.org/10.14321/realanalexch.39.1.0057). The answer is no.

Compactness cannot be dropped. Ciesielski and Jasinski found an unbounded closed perfect set with a $`C^\infty`$ map onto its square.

The idea is to choose a probability measure $`\nu`$ on $`P`$ whose image under $`h`$ is almost $`\nu\otimes\nu`$. Condition (1) then says that a small cube around a typical point has $`\nu`$-measure at most a constant times the product of the measures of two cubes around independent points with the same distribution. For a measure without atoms this cannot happen.

## 0. Small cases

Condition (1) makes $`h`$ continuous. Suppose $`P\times P\subset h(P)`$.

If $`P`$ is finite, then $`|P|^2\le|P|`$, which is false for $`|P|\ge2`$.

Let $`P`$ be countably infinite. Write $`P^{(\beta)}`$ for the Cantor–Bendixson derivatives. Since $`P`$ is compact and countable, there is a largest ordinal $`\alpha`$ with $`P^{(\alpha)}\ne\emptyset`$, the set $`P^{(\alpha)}`$ is finite, and $`\alpha\ge1`$. We claim $`(P\times P)^{(\beta)}\subset h(P^{(\beta)})`$ for all $`\beta`$. This holds for $`\beta=0`$. If it holds for $`\beta`$ and $`z`$ is a limit of distinct points $`z_j=h(t_j)`$ of $`(P\times P)^{(\beta)}`$ with $`t_j\in P^{(\beta)}`$, then the $`t_j`$ are distinct, a subsequence converges to some $`t\in P^{(\beta+1)}`$, and $`h(t)=z`$. If $`\beta`$ is a limit ordinal, then for $`z\in(P\times P)^{(\beta)}`$ the compact sets $`h^{-1}(z)\cap P^{(\gamma)}`$, $`\gamma<\beta`$, are non-empty and decreasing, so they have a common point. This proves the claim. Now $`(P\times P)^{(\alpha)}`$ contains $`\{x\}\times P^{(\alpha)}`$ for every $`x\in P`$, so it is infinite, while $`h(P^{(\alpha)})`$ is finite. This is a contradiction.

From now on $`P`$ is uncountable. Then $`P`$ contains a non-empty perfect set and carries a Borel probability measure $`\mu`$ without atoms. Put $`\kappa=1/32`$.

## 1. A self-consistent measure

**Lemma 1.** There is a Borel probability measure $`\nu`$ on $`P`$ with

```math
h_*\nu=\lambda,\qquad \lambda=(1-\kappa)\,\nu\otimes\nu+\kappa\,\mu\otimes\mu . \tag{2}
```

It has no atoms.

*Proof.* Let $`\mathcal M`$ be the set of Borel probability measures on $`P`$ with the weak-* topology, a compact convex subset of $`C(P)^*`$. Let $`Q=h^{-1}(P\times P)`$, a compact subset of $`P`$ which $`h`$ maps onto $`P\times P`$. For $`\nu\in\mathcal M`$ let $`\Phi(\nu)`$ be the set of all $`\nu'\in\mathcal M`$ with $`h_*\nu'=(1-\kappa)\nu\otimes\nu+\kappa\mu\otimes\mu`$.

The set $`\Phi(\nu)`$ is not empty. Indeed, the image of the probability measures on $`Q`$ under $`h_*`$ is a compact convex set of probability measures on $`P\times P`$ that contains all point masses, so it contains all probability measures on $`P\times P`$. The set $`\Phi(\nu)`$ is convex and closed. The graph $`\{(\nu,\nu'):\nu'\in\Phi(\nu)\}`$ is closed, because $`\nu'\mapsto h_*\nu'`$ and $`\nu\mapsto\nu\otimes\nu`$ are weak-* continuous on $`\mathcal M`$. By the fixed point theorem of Kakutani, Fan and Glicksberg there is $`\nu\in\Phi(\nu)`$.

Let $`a=\max_t\nu\{t\}`$ and suppose $`a>0`$. Choose $`t`$ with $`\nu\{t\}=a`$ and let $`h(t)=(z_1,z_2)`$. As $`\mu`$ has no atoms, (2) gives

```math
a\le\nu(h^{-1}(h(t)))=(1-\kappa)\,\nu\{z_1\}\,\nu\{z_2\}\le(1-\kappa)a^2 ,
```

so $`a\ge1/(1-\kappa)>1`$, which is impossible. ∎

Fix $`\nu`$ and $`\lambda`$ as in Lemma 1. For every Borel set $`A\subset P\times P`$,

```math
\lambda(A)\le(\nu\otimes\nu)(A)+\kappa . \tag{3}
```

## 2. The local inequality

We use the maximum norm. For $`n\ge1`$ let

```math
P_n=\{t\in P:\ |h(s)-h(t)|\le n|s-t|\ \text{ for all } s\in P \text{ with } |s-t|<1/n\}.
```

These sets are closed and increasing, and by (1) their union is $`P`$. Fix $`n`$ with $`\nu(P\setminus P_n)\le1/32`$, and put $`K=32\,(2n+1)^{2d}`$.

For $`\varepsilon>0`$ divide $`\mathbb R^d`$ into the half-open cubes $`\varepsilon(k+[0,1)^d)`$, $`k\in\mathbb Z^d`$. Let $`J(t)`$ be the cube containing $`t`$ and

```math
U(t)=\nu(J(t)),\qquad u_\varepsilon=\max_{t\in P}U(t).
```

Since $`\nu`$ has no atoms and $`P`$ is compact, $`u_\varepsilon\to0`$ as $`\varepsilon\to0`$. Fix $`\varepsilon<1/n`$ with

```math
K u_\varepsilon\le\tfrac12 . \tag{4}
```

For $`z=(z_1,z_2)\in P\times P`$ let $`S(z)=J(z_1)\times J(z_2)`$, and let $`S^*(z)`$ be the union of the $`(2n+1)^{2d}`$ cubes $`\varepsilon(k+[0,1)^{2d})`$ whose index $`k\in\mathbb Z^{2d}`$ differs from the index of $`S(z)`$ by at most $`n`$ in every coordinate. Call $`z`$ *bad* if $`\lambda(S^*(z))>K\,(\nu\otimes\nu)(S(z))`$. The set $`B`$ of bad points is the part in $`P\times P`$ of a finite union of cubes $`S`$. Summing over these cubes, and noting that each cube of the grid lies in $`S^*`$ for exactly $`(2n+1)^{2d}`$ cubes $`S`$,

```math
(\nu\otimes\nu)(B)\le\frac1K\sum_{S}\lambda(S^*)\le\frac{(2n+1)^{2d}}K=\frac1{32}. \tag{5}
```

Let $`t\in P_n`$. If $`s\in J(t)\cap P`$, then $`|s-t|<\varepsilon<1/n`$, so $`|h(s)-h(t)|\lt n\varepsilon`$ (or $`s=t`$), and if $`h(t)\in P\times P`$, then $`h(s)`$ lies in $`S^*(h(t))`$. Hence $`J(t)\cap P\subset h^{-1}(S^*(h(t)))`$. If moreover $`h(t)=(z_1,z_2)`$ is not bad, then by (2)

```math
U(t)\le\lambda(S^*(h(t)))\le K\,U(z_1)\,U(z_2). \tag{6}
```

## 3. The contradiction

For $`\theta>0`$ let $`g(\theta)=\nu\{t:U(t)\ge\theta\}`$. This is a non-increasing function.

**Lemma 2.** $`g(\theta)\le g(2\theta)^2+\frac3{32}`$ for every $`\theta>0`$.

*Proof.* Let $`U(t)\ge\theta`$ with $`t\in P_n`$, $`h(t)=(z_1,z_2)\in P\times P`$ not bad. By (6) and (4),

```math
\theta\le K\,U(z_1)U(z_2)\le K u_\varepsilon\min(U(z_1),U(z_2))\le\tfrac12\min(U(z_1),U(z_2)).
```

So $`h(t)`$ lies in $`A=\{z:U(z_1)\ge2\theta,\ U(z_2)\ge2\theta\}`$, and $`(\nu\otimes\nu)(A)=g(2\theta)^2`$. By (2) we have $`h(t)\in P\times P`$ for $`\nu`$-almost every $`t`$. Together with (3) and (5) this gives

```math
g(\theta)\le\nu(P\setminus P_n)+\lambda(A\cup B)\le\tfrac1{32}+g(2\theta)^2+\tfrac1{32}+\kappa . \qquad\square
```

For $`\theta>u_\varepsilon`$ we have $`g(\theta)=0`$. If $`g(2\theta)\le\frac18`$, then Lemma 2 gives $`g(\theta)\le\frac1{64}+\frac6{64}<\frac18`$. By induction $`g(2^{-j})\le\frac18`$ for all $`j\ge0`$, because $`u_\varepsilon\le\frac12<1`$. But $`g(2^{-j})\to\nu\{U>0\}=1`$ as $`j\to\infty`$, since only finitely many cubes meet $`P`$ and the cubes with $`\nu(J)=0`$ have total measure zero. This contradiction proves the theorem. ∎

## 4. Remarks

* Continuity alone is not enough for the conclusion, since every totally disconnected compact perfect subset of $`\mathbb R`$ is homeomorphic to its square.
* The derivative of $`h`$ plays no role beyond (1). In particular the theorem covers maps that are Lipschitz near each point with a constant depending on the point.
