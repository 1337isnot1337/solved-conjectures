# A comparison from local lattice balls to walks with local exclusion

[Box theorem and notation](README.md) · [Issue 2462](https://github.com/1337isnot1337/solved-conjectures/issues/2462)

Fix $d\ge2$ and $w\ge2$. Use the finite algebraic endpoints $b_w,U_w$ of the box theorem. For any connected infinite simple graph $G$, let $c_n(G,o)$ be the number of self-avoiding walks of length $n$ from $o$. Suppose **every** rooted ball of radius $R$ in $G$ is isomorphic as an induced rooted graph to the corresponding lattice ball, with

```math
 R\ge\max\{3,2(d-1)(2w-1)\}.
```

In the other direction relax the lattice walk rule. Forbid a return to a previously visited vertex only when the intervening subwalk, including its endpoints, lies in **some** translate of $Q_w$. Write $\lambda_w$ for the exponential growth rate of the allowed walks from zero. This rate exists by submultiplicativity.

Then, at every vertex $o$,

```math
 b_w \le \liminf_{n\to\infty} c_n(G,o)^{1/n}
 \le \limsup_{n\to\infty} c_n(G,o)^{1/n}
 \le \mu \le \lambda_w \le U_w. \tag{2}
```

The estimates are uniform in the root and the graph. Neither vertex transitivity nor existence of a rooted growth limit is assumed. With the quantitative displacement input specified below there is $a_d>0$ such that

```math
 \log(U_w/b_w)
 =O_d\left(\frac{\log w}{w}\exp(-a_d\log^\ast w)\right).
 \tag{3}
```

Here $\log^\ast$ counts successive logarithms down to a bounded argument. This provides a quantitative comparison at the lattice in the setting of [Grimmett and Li's locality question](https://arxiv.org/abs/1412.0150). It does not address arbitrary limiting graphs.

## 1. Straight rays and half-tubes

We recall the local covering argument for lattices, related to [Benjamini and Ellis](https://arxiv.org/abs/1409.7587). Label the edges out of $o$ by the positive and negative coordinate vectors using a ball chart. Opposite edges are recognizable at any vertex. Their two neighbors have no common neighbor other than the vertex itself. For a nonopposite pair there is exactly one other common neighbor, completing a square.

Transport the labels across an edge of label $e$ by assigning $-e$ to the edge back, $e$ to its opposite and each perpendicular label to the parallel edge of its square. In a lattice chart these are the usual translated labels, since any initial assignment respecting opposite pairs is a signed permutation of the axes. Transport reverses on backtracking and gives the same frame after interchanging consecutive perpendicular steps. For the latter fact use a radius-three chart at the start of the two steps. All neighbors of the far corner and both transports are visible in it.

Thus words with the same displacement give the same endpoint and frame, by commuting different axes and cancelling inverse pairs. This gives a graph covering $`\pi:\mathbb Z^d\to G`$ with $\pi(0)=o$, locally bijective on neighbors. Lifting walks gives the upper comparison with $c_n$. Also $\pi$ maps every radius-$`R`$ ball onto the radius-$`R`$ ball at its image by path lifting. Equality of cardinalities gives injectivity there.

Arbitrarily long geodesics from $o$ lift to lattice geodesics, since any shortcut would project to a shorter walk. In each lift some signed coordinate occurs at least $1/d$ of the time. Move all its steps to the front. The same endpoint and length in $G$ make the reordered projection geodesic as well. One signed direction occurs this way at arbitrarily large lengths, so its positive ray projects to a geodesic ray. Call that direction the first axis.

Take any width-$`2w`$ coordinate half-tube around the ray, placing the ray at any transverse site of the cross-section. The tube starts at longitudinal coordinate zero. Each site is at distance at most $r=(d-1)(2w-1)$ from the ray at its longitudinal coordinate. If two sites at coordinates $i,j$ project to the same vertex, geodesicity gives $`|i-j|\le2r`$. Both sites then lie in the radius-$`2r`$ ball about the ray vertex at $`\lfloor(i+j)/2\rfloor`$. Hence they coincide. The entire half-tube embeds, with no need to classify the possible global identifications.

## 2. Lower bound at all lengths

Choose a maximizing weak-bridge test in the box proof, with $z_w B_{p,q,i}(z_w)=1$. Orient it along the ray and choose the transverse position of the ray so that the initial $p$ lies at the origin after translation. Use the same alternating concatenation, making independent choices with probabilities $`b_w^{-(|\gamma|+1)}`$ for each bridge followed by its separator. Each such word has length at most $N=(2w)^d$.

In any prefix of length $n$ the completed words are uniquely readable. Their total length is at least $n-N$, so the probability of that prefix is at most $`b_w^{N-n}`$. The embedding preserves distinct prefixes. Hence

```math
 c_n(G,o)\ge b_w^{n-N}
```

for every $n$. This also proves the claimed uniformity.

## 3. Upper bound with local exclusion

This rule gives a finite automaton. If a forbidden segment exists, take a shortest one. All vertices up to its last step are distinct and lie in a translate of $Q_w$, hence its length is at most $w^d$. Remembering the last $w^d$ directions therefore suffices. In particular $\lambda_w$ is an algebraic number, the spectral radius of the reachable transition matrix with one transition counted for each allowed direction.

Every contiguous piece inside a single cell of **any** translated grid is self-avoiding. Thus the weight inequalities in Sections 2–4 of the [box proof](README.md) hold verbatim for these walks, including the two outer pieces. For the entropy bound, every translated block of length $t\le w$ is self-avoiding. A return within it would give a closed segment of length at most $w$, of coordinate ranges at most $`\lfloor w/2\rfloor`$, and hence a forbidden segment. The block law is still supported on the set used to compute $M_t(k)$. Its entropy is at least $t\log\lambda_w$ by the same reconstruction argument. Substituting $\lambda_w$ for $\mu$ on the left of the finite bounds proves (2).

## 4. Quantitative rate

Use [Arikök, Panagiotis, Pischke and Powell, v1, Corollary 1.3](https://arxiv.org/html/2610.40520v1#S1.Thmtheorem3). For some $c>0$ and all large $t$ the uniform self-avoiding walk has

```math
 \Pr(R(\eta)>t\delta_t)\le e^{-t^{2/3}},
 \qquad \delta_t=2d\exp(-c\log^\ast t),
```

where $R(\eta)$ is the sum of coordinate ranges in the box proof. This follows since it is bounded by $2d$ times the maximal displacement. Use also the classical Hammersley–Welsh bound $`\log c_t\le t\log\mu+O_d(\sqrt t)`$, recalled in the [same paper](https://arxiv.org/html/2610.40520v1).

Take $`t=\lfloor\log w\rfloor`$ and $`k=\lceil2t^{1/3}\rceil`$, both admissible for large $w$. The exceptional contribution to $M_t(k)/c_t$ is at most $`2^{t/k}e^{-t^{2/3}}\le1`$, giving

```math
 k\left(t^{-1}\log M_t(k)-\log\mu\right)
 \le\delta_t+O_d(t^{-1/6}).
```

In the formula for $U_w$ use this one pair. With $h=\lceil\log w\rceil$ and $D=2dhk$, subtract $(w+D)\log b_w$. The resulting upper bound is

```math
 (w+D)\log(U_w/b_w)
 \le O_d(\log t)+2dh\left(\delta_t+O_d(t^{-1/6})\right)
      +D\log(\mu/b_w).
```

The last term tends to zero by the simpler finite bound in the box proof. Since $`\log^\ast t=\log^\ast w+O(1)`$, this proves (3). The same rate holds if the auxiliary range enumeration is restricted to this one logarithmic block length, requiring only polynomially many such walks in $w$ for fixed $d$. This cost statement excludes the larger finite-box bridge computation.

The quantitative rate uses the cited preprint. The finite inequalities and qualitative little-o result do not depend on its quantitative estimates. Neither comparison determines the exact value asked for in ProofAtlas 405.
