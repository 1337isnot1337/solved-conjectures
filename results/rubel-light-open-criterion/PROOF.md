# A light open mapping whose first component is not harmonic after any homeomorphism

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

A mapping is *light* if each of its fibres is totally disconnected, and *open* if it maps open sets to open sets. Let $`u`$ be a continuous real function on $`\mathbb R^n`$. L. A. Rubel asked when there are a homeomorphism $`\varphi`$ of $`\mathbb R^n`$ and a harmonic function $`v`$ on $`\mathbb R^n`$ with $`v=u\circ\varphi`$. He asked whether it is necessary and sufficient that $`u`$ is the first component of a light open mapping $`U=(u,\mu_2,\dots,\mu_n)`$ of $`\mathbb R^n`$ into $`\mathbb R^n`$ ([Problem 3.20 of Hayman and Lingham](https://arxiv.org/pdf/1809.07200v2#page=67)). The source prints the mapping as $`(u,\mu_1,\dots,\mu_n)`$, which has $`n+1`$ entries. We use the natural reading with $`n`$ components. We show that this condition is not sufficient for any $`n\ge3`$, even near a single point.

Let $`\phi(s)=e^{-1/s^2}\sin\frac1s`$ for $`s\ne0`$ and $`\phi(0)=0`$. This is a $`C^\infty`$ function on $`\mathbb R`$. For $`n\ge3`$ let

```math
U(x)=\bigl(x_1^2-x_2^2+\phi(x_3),\;2x_1x_2,\;x_3,\dots,x_n\bigr),\qquad u(x)=x_1^2-x_2^2+\phi(x_3). \tag{1}
```

**Theorem.** Let $`n\ge3`$.

1. The mapping $`U:\mathbb R^n\to\mathbb R^n`$ is $`C^\infty`$, open and onto, and every point has at most two preimages. In particular $`U`$ is a light open mapping with the first component $`u`$.
2. Let $`W`$ be a neighbourhood of $`0`$ in $`\mathbb R^n`$. There are no homeomorphism $`h`$ from $`W`$ onto an open set $`W'\subset\mathbb R^n`$ and real analytic function $`v`$ on $`W'`$ with $`u=v\circ h`$ on $`W`$.

Harmonic functions are real analytic. So there is no homeomorphism $`\varphi`$ of $`\mathbb R^n`$ for which $`u\circ\varphi`$ is harmonic, and also no homeomorphism from another domain onto $`\mathbb R^n`$ with this property.

## Proof of part 1

Let $`P(x)=(x_1^2-x_2^2,2x_1x_2,x_3,\dots,x_n)`$. This is the product of the mapping $`w\mapsto w^2`$ of $`\mathbb C`$ and the identity of $`\mathbb R^{n-2}`$. Both are open and onto, so $`P`$ is open and onto. Each point has at most two preimages. The mapping $`H(y)=(y_1+\phi(y_3),y_2,\dots,y_n)`$ is a diffeomorphism of $`\mathbb R^n`$ with the inverse $`y\mapsto(y_1-\phi(y_3),y_2,\dots,y_n)`$. Since $`U=H\circ P`$, part 1 follows. $`\square`$

## Proof of part 2

Let $`S=\{x\in\mathbb R^n:u(x)=0\}`$, that is, $`x_1^2=x_2^2-\phi(x_3)`$.

**Small loops in $`S`$.** For $`k\ge0`$ let

```math
a_k=\frac1{(2k+2)\pi},\qquad b_k=\frac1{(2k+1)\pi}.
```

Then $`\phi(a_k)=\phi(b_k)=0`$, and $`\phi\lt0`$ in $`(a_k,b_k)`$. Let $`c_k`$ be the closed curve that consists of the two arcs

```math
x_1=\pm\sqrt{-\phi(s)},\qquad x_2=0,\qquad x_3=s,\qquad x_4=\dots=x_n=0\qquad(a_k\le s\le b_k).
```

It lies in $`S`$. As $`k\to\infty`$, the curves $`c_k`$ shrink to the point $`0`$.

**Lemma.** No curve $`c_k`$ is null-homotopic in $`S`$.

*Proof.* Let $`m`$ be the midpoint of $`(a_k,b_k)`$, and choose $`\varepsilon\gt0`$ such that $`J=[m-\varepsilon,m+\varepsilon]`$ lies in $`(a_k,b_k)`$. If $`x\in S`$ and $`x_3\in J`$, then $`x_1^2=x_2^2-\phi(x_3)\gt0`$. So $`x_1\ne0`$. Let

```math
g(x)=\begin{cases}\exp\bigl(\pi i\,(1+\frac{x_3-m}\varepsilon)\bigr)&\text{if }x\in S,\ x_3\in J,\ x_1\gt0,\\1&\text{for all other }x\in S.\end{cases}
```

This is a continuous mapping from $`S`$ to the unit circle. Indeed, let $`Q_1=\{x\in S:x_3\in J,\ x_1\ge0\}`$ and let $`Q_2`$ be the set of all $`x\in S`$ with $`x_3\notin(m-\varepsilon,m+\varepsilon)`$ or with $`x_3\in J`$ and $`x_1\le0`$. Both sets are closed, and their union is $`S`$. By the last remark $`x_1\ne0`$ whenever $`x\in S`$ and $`x_3\in J`$. So $`g`$ is given by the exponential on $`Q_1`$. On $`Q_2`$ it is equal to $`1`$, because the exponential is $`1`$ for $`x_3=m\pm\varepsilon`$. So $`g`$ is continuous on both closed sets, and hence on $`S`$.

On the arc of $`c_k`$ with $`x_1\le0`$ the function $`g`$ is constant. On the other arc $`g`$ goes around the circle exactly once as $`s`$ grows from $`a_k`$ to $`b_k`$. So $`g\circ c_k`$ has degree $`\pm1`$, and $`c_k`$ is not null-homotopic in $`S`$. $`\square`$

**Conclusion.** Suppose that $`h:W\to W'`$ and $`v`$ exist as in part 2. We may assume that $`W`$ is open. Then $`h`$ maps $`S\cap W`$ homeomorphically onto the zero set $`N`$ of $`v`$ in $`W'`$. Zero sets of real analytic functions can be triangulated ([Łojasiewicz 1964](https://www.numdam.org/item/ASNSP_1964_3_18_4_449_0/)), so they are locally contractible. Hence there is a neighbourhood $`N_0`$ of $`h(0)`$ in $`N`$ that can be contracted to a point inside $`N`$. Then $`S_0=h^{-1}(N_0)`$ is a neighbourhood of $`0`$ in $`S`$ that can be contracted to a point inside $`S`$. For large $`k`$ the curve $`c_k`$ lies in $`S_0`$, so it is null-homotopic in $`S`$. This contradicts the Lemma. $`\blacksquare`$

## Remarks

* *The global statement and Liouville's theorem.* If the image of $`U`$ is allowed to be a proper subset of $`\mathbb R^n`$, there is a simpler reason why the condition is not sufficient on the whole space. The mapping $`(\arctan x_1,x_2,\dots,x_n)`$ is a homeomorphism onto its image, and its first component is bounded and not constant. By Liouville's theorem it is not harmonic after any homeomorphism of $`\mathbb R^n`$. This happens for $`n=2`$ as well. There Stoilow's theorem gives a function that is harmonic in the plane or in a disc. The theorem above excludes any weaker version of this kind for $`n\ge3`$, because it is local and because $`U`$ is onto.
* *Quasiregular mappings.* Write $`w=x_1+ix_2`$. If we replace $`w^2`$ by $`w^2/|w|`$ and $`\phi(s)`$ by $`s^2\sin\frac1s`$, both defined as $`0`$ at $`0`$, then $`U`$ is the composition of the standard winding mapping and a bi-Lipschitz homeomorphism. So it is quasiregular. The proof of part 2 stays the same, with $`|x_1|=-\phi(s)`$ on $`c_k`$. So quasiregular mappings do not give a sufficient condition either.
* *What stays open.* We do not treat the question whether the condition is necessary for nonconstant functions $`u`$. (A constant function is harmonic, but it is not the first component of an open mapping, because the image would lie in a hyperplane.) The problem of finding a topological characterisation of harmonic functions in $`\mathbb R^n`$, $`n\ge3`$, also stays open.
