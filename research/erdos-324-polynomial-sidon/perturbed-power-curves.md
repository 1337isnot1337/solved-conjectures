# Curve and surface obstructions for a power with a linear term

[Erdős #324 research](README.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

Fix an integer $`e\geq62`$ and a positive rational $`\lambda`$. For $`f(X)=X^e+\lambda X`$, use the projective collision threefold

```math
Y\colon X_1^e+X_2^e-X_3^e-X_4^e+\lambda L W^{e-1}=0,
\qquad L=X_1+X_2-X_3-X_4.
```

Write $`U`$ for the open subset where $`W\ne0`$ and every nonempty proper subsum of the five terms is nonzero. It contains every nontrivial collision on pairs of distinct positive rational inputs. Indeed, strict increase forces all four inputs to differ, and equality of the two ordinary pair sums would contradict strict convexity at fixed pair sum. Thus all five terms are nonzero. Any proper vanishing subsum would give a two-term one, possibly by taking the complement. Cancellation of two power terms would force a shared input. Cancellation involving the linear term would leave a three-term equation between positive rational $`e`$-th powers. Clearing denominators would contradict Fermat's last theorem.

## Unconditional genus bound

For every irreducible projective curve in $`Y`$ meeting $`U`$, let $`C`$ be its normalization, let $`g`$ be the geometric genus, and let $`h`$ be the degree of the pullback of the projective hyperplane bundle. Then

```math
(e-61)h\leq24(g-1).
```

In particular $`g\geq2`$. The inequality gives a bound proportional to the degree, rather than only excluding genera zero and one.

To prove it, work over an algebraically closed field of characteristic zero. The pullback coordinate sections $`X_i,W`$ and the section $`L`$ are all nonzero and each has a zero divisor of degree $`h\gt0`$. Let $`S_0`$ be the union of zeros of the four $`X_i`$ and of $`L`$. Let $`S`$ also include the zeros of $`W`$, and let $`b`$ be the degree of the part of the zero divisor of $`W`$ outside $`S_0`$. Hence $`|S|\leq5h+b`$.

Divide the projective equation by $`\lambda LW^{e-1}`$. Its four remaining terms are $`S`$-units and there is no proper vanishing subsum. The [Brownawell–Masser ratio bound as stated in Fuchs–Zannier, Lemma 2.2](https://ems.press/content/serial-article-files/31810#page=8) bounds the degree of each ratio by $`6(2g-2+|S|)`$. At a zero of $`W`$, at least two of the $`X_i`$ are nonzero, since they cannot all vanish there and one nonzero term alone cannot satisfy the equation at infinity. Each nonzero $`X_i`$ contributes a pole of order at least $`(e-1)\mathop{\mathrm{ord}}(W)`$ to its ratio. Outside $`S_0`$ all four $`X_i`$ are nonzero. Thus the sum of the four degrees is at least $`2(e-1)(h+b)`$. The largest degree is at least $`(e-1)(h+b)/2`$. Combining the estimates gives

```math
(e-61)h+(e-13)b\leq24(g-1),
```

which proves the asserted bound.

## Unconditional surface consequence

Every irreducible projective surface in $`Y`$ meeting $`U`$ is of general type. Here general type is a birational property, so use a smooth complex projective minimal model and the associated birational map to the surface. Its generic open set maps isomorphically onto a dense open set meeting $`U`$.

- A ruled surface or a surface of Kodaira dimension one has a family of rational or elliptic fibers covering a dense open set. A general fiber then gives a curve meeting $`U`$ and contradicts the genus bound.
- A projective K3 surface has infinitely many distinct rational curves by [Chen–Gounelas–Liedtke, Theorem A](https://arxiv.org/abs/1907.01207). Their union is Zariski dense on a surface. The same holds on an Enriques surface by its finite K3 cover. Thus one of them gives a rational curve meeting $`U`$ after the birational map.
- In the abelian and bielliptic cases there is a dominant generically finite rational map from an abelian surface $`A`$ to the original surface. Take a smooth ample curve $`C_0`$ on $`A`$. Its stabilizer under translations is finite, since an ample divisor has finite polarization kernel. The curves $`[n]C_0`$ have degree growing quadratically in $`n`$ against any ample divisor. Indeed, $`[n]^*`$ on numerical divisor classes multiplies by $`n^2`$, and the restriction $`[n]|_{C_0}`$ has generic degree at most the order of the finite stabilizer. A torsion translation outside that stabilizer meets $`C_0`$ in only finitely many points. Translate $`[n]C_0`$ generally so as to avoid the finite indeterminacy set of the rational map and to meet the open set on which the map is finite and whose image meets $`U`$. The image curves have genus at most that of $`C_0`$. Their degrees in the given projective embedding grow without bound. To see this, the mobile pullback of the hyperplane class to $`A`$ has positive intersection with $`C_0`$, and its intersection with the translated curves grows quadratically. Passing to their images divides by at most the generic degree of the rational map. This contradicts the degree-proportional genus inequality.

The classification of complex projective surfaces exhausts the types of Kodaira dimension below two. All surfaces meeting $`U`$ therefore have Kodaira dimension two.

## Conditional finiteness

Assume weak Bombieri–Lang for projective varieties of general type of dimensions two and three. Then $`f`$ above has only finitely many nontrivial collisions on distinct positive rational inputs. For integral $`\lambda`$, a sufficiently large integer translate of $`f`$ would give an integer-coefficient polynomial as in #324.

The hypersurface $`Y`$ is geometrically irreducible since its hyperplane section at $`W=0`$ is the smooth irreducible Fermat surface. There is no singular point at infinity. In the affine chart a singular point has every $`X_i`$ a nonzero root of $`eX^{e-1}+\lambda`$. Its Hessian is diagonal and invertible, so the only possible singularities are isolated ordinary double points. Adjunction gives $`K_Y=\mathcal O_Y(e-5)`$. Blowing up the ordinary double points resolves them and the discrepancy is one: in ambient dimension four the blow-up discrepancy is three and the defining equation has multiplicity two. Thus a resolution has big canonical bundle and is of general type.

By the dimension-three hypothesis the rational points of $`Y`$ lie in a proper closed set. A surface component meeting $`U`$ is of general type by the preceding argument. The dimension-two hypothesis then puts its rational points inside a proper closed subset as well. We can apply these hypotheses to smooth models, passing back to the varieties on the birational open sets and retaining the complements among the lower-dimensional subsets. Geometric components that are not themselves defined over $`\mathbb Q`$ contribute rational points only in their intersections with distinct conjugates, also of smaller dimension. This reduces the positive nontrivial rational collisions to points and finitely many curves meeting $`U`$. The normalization of each such curve has genus at least two, so Faltings' theorem gives finiteness; the singular points of each curve form a finite set.

The genus and surface bounds are unconditional. Non-density of rational points on the threefold and its surface subvarieties remains the arithmetic input. The [homogeneous Fermat-surface reduction](README.md#a-conditional-polynomial-from-a-single-surface) already gives a conditional solution using a dimension-two hypothesis alone; the present calculation tests a different polynomial family.
