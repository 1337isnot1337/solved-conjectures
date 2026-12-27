# Rubel’s two conjectures on L-atoms

## Questions

L. A. Rubel posed two problems on analytic functions that “leave their range”. They are Problems 5.55 and 2.56 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

Let $`X`$ be a domain in $`\mathbb C`$, or $`X=\mathbb C^n`$. For a function $`h`$ analytic in $`X`$ let $`G_h=h(X)`$. We say that a sequence $`(z_k)`$ in $`X`$ *goes to the boundary* if every compact subset of $`X`$ contains $`z_k`$ for only finitely many $`k`$. The function $`h`$ has the *L-property* on such a sequence if every compact subset of $`G_h`$ contains $`h(z_k)`$ for only finitely many $`k`$. Two analytic functions $`f,g`$ form an *ordered L-pair* if $`g`$ has the L-property on every sequence that goes to the boundary and on which $`f`$ has the L-property. A non-constant analytic function $`\alpha`$ is an *L-atom* if for every $`f`$ such that $`f,\alpha`$ is an ordered L-pair there is a function $`\varphi`$ analytic on $`G_\alpha`$ with $`f=\varphi\circ\alpha`$.

- **Problem 5.55.** Let $`X=D`$ be the unit disc. Prove or disprove that $`\alpha`$ is an L-atom if and only if it is univalent. What happens if $`D`$ is replaced by more general domains?
- **Problem 2.56.** Let $`X=\mathbb C^n`$. Prove or disprove that an entire function $`f`$ is an L-atom if and only if there are entire functions $`f_2,\dots,f_n`$ such that $`(f,f_2,\dots,f_n)`$ is an analytic automorphism of $`\mathbb C^n`$. Rubel could prove this for $`n=1`$.

## Answers

**Theorem 1.** Let $`\Omega`$ be any domain in $`\mathbb C`$. A non-constant analytic function on $`\Omega`$ is an L-atom if and only if it is univalent.

**Theorem 2.** For every $`n\ge2`$ the function $`\alpha(z)=z_1z_2`$ is an L-atom on $`\mathbb C^n`$, but it is not a component of an automorphism of $`\mathbb C^n`$.

**Theorem 3.** Let $`n\ge1`$. A non-constant polynomial $`\alpha`$ is an L-atom on $`\mathbb C^n`$ if and only if it is not of the form $`p\circ\beta`$ with a polynomial $`\beta`$ and a polynomial $`p`$ of degree at least 2 in one variable.

So the conjecture in Problem 5.55 is true, for all plane domains. The conjecture in Problem 2.56 is false for every $`n\ge2`$. One direction of it is true: a component of an automorphism is an L-atom. By Theorem 3 almost all polynomials are L-atoms if $`n\ge2`$.

**Lemma 4.** Let $`f`$ and $`\alpha`$ be analytic in $`X`$, with $`\alpha`$ not constant.

- (a) If $`f,\alpha`$ is an ordered L-pair, then $`f`$ is bounded on $`\alpha^{-1}(K)`$ for every compact $`K\subset G_\alpha`$.
- (b) If $`f(X)=\mathbb C`$ and $`f`$ is bounded on $`\alpha^{-1}(K)`$ for every compact $`K\subset G_\alpha`$, then $`f,\alpha`$ is an ordered L-pair.

*Proof.* (a) Suppose that $`f`$ is not bounded on $`\alpha^{-1}(K)`$. Then there are $`z_k\in\alpha^{-1}(K)`$ with $`|f(z_k)|\to\infty`$. This sequence goes to the boundary, and $`f`$ has the L-property on it, because compact sets are bounded. But $`\alpha(z_k)\in K`$ for all $`k`$, so $`\alpha`$ does not have the L-property on it.

(b) Let $`f`$ have the L-property on $`(z_k)`$. Since $`G_f=\mathbb C`$, this means $`|f(z_k)|\to\infty`$. So for every compact $`K\subset G_\alpha`$ the set $`\alpha^{-1}(K)`$ contains $`z_k`$ for only finitely many $`k`$. Hence $`\alpha`$ has the L-property on $`(z_k)`$. ∎

## 1. Plane domains

*Proof of Theorem 1.* If $`\alpha`$ is univalent, then $`f=(f\circ\alpha^{-1})\circ\alpha`$ for every analytic $`f`$. So $`\alpha`$ is an L-atom.

Suppose that $`\alpha`$ is not univalent. Then $`\alpha(a_0)=\alpha(b_0)`$ for two different points $`a_0,b_0`$. Take disjoint discs $`U\ni a_0`$ and $`V\ni b_0`$ in $`\Omega`$. The set $`\alpha(U)\cap\alpha(V)`$ is open and not empty. The zeros of $`\alpha'`$ are countably many. So there are $`a\in U`$ and $`b\in V`$ with

```math
\alpha(a)=\alpha(b),\qquad a\ne b,\qquad\alpha'(a)\ne0 .
```

Let $`g(z)=\dfrac{\alpha(z)-\alpha(a)}{z-a}`$. This function is analytic in $`\Omega`$ with $`g(a)=\alpha'(a)\ne0`$ and $`g(b)=0`$. It is bounded on $`\alpha^{-1}(K)`$ for every compact $`K\subset\mathbb C`$: near $`a`$ it is bounded because it is continuous, and away from $`a`$ the numerator is bounded on $`\alpha^{-1}(K)`$ and the denominator is bounded from below.

*Claim.* There is a function $`F`$ analytic on $`G=G_\alpha`$ such that $`f=F\circ\alpha+g`$ maps $`\Omega`$ onto $`\mathbb C`$.

Suppose this is shown. For compact $`K\subset G`$ the function $`F\circ\alpha`$ is bounded on $`\alpha^{-1}(K)`$, and so is $`f`$. By Lemma 4 (b) the functions $`f,\alpha`$ form an ordered L-pair. But $`f(a)-f(b)=g(a)-g(b)\ne0`$ and $`\alpha(a)=\alpha(b)`$. So $`f`$ is not a function of $`\alpha`$, and $`\alpha`$ is not an L-atom.

*Proof of the claim.* The set $`G`$ is a domain in $`\mathbb C`$. Let $`K_1\subset K_2\subset\cdots`$ be compact sets with union $`G`$ such that $`K_n`$ lies in the interior of $`K_{n+1}`$ and every component of $`\widehat{\mathbb C}\setminus K_n`$ meets $`\widehat{\mathbb C}\setminus G`$. For each $`n`$ the set $`\mathrm{int}(K_{n+1})\setminus K_n`$ is open and not empty. So there is a point $`z_n\in\Omega`$ with $`\alpha'(z_n)\ne0`$ and $`w_n=\alpha(z_n)`$ in this set. There are a closed disc $`\Delta_n\subset\mathrm{int}(K_{n+1})\setminus K_n`$ with centre $`w_n`$ and radius $`\rho_n>0`$ and a compact neighbourhood $`V_n\subset\Omega`$ of $`z_n`$ such that $`\alpha`$ is univalent in a neighbourhood of $`V_n`$ and maps $`V_n`$ onto $`\Delta_n`$. Let

```math
C_n=\max_{V_n}|g|,\qquad\lambda_n=\frac{C_n+n+2}{\rho_n},\qquad L_n(w)=\lambda_n(w-w_n).
```

Every component of $`\widehat{\mathbb C}\setminus(K_n\cup\Delta_n)`$ meets $`\widehat{\mathbb C}\setminus G`$, since removing the closed disc $`\Delta_n`$ from a component of $`\widehat{\mathbb C}\setminus K_n`$ leaves a connected set. By Runge’s theorem we find one after the other analytic functions $`F_1,F_2,\dots`$ on $`G`$ with

```math
|F_n|\le2^{-n-1}\text{ on }K_n,\qquad|F_1+\cdots+F_n-L_n|\le\tfrac12\text{ on }\Delta_n .
```

The series $`F=\sum F_n`$ converges uniformly on compact subsets of $`G`$. Since $`\Delta_n\subset K_{n+1}`$, we have $`|F-L_n|\le\frac12+\sum_{j>n}2^{-j-1}\le1`$ on $`\Delta_n`$.

Let $`c\in\mathbb C`$, and let $`n\ge|c|`$. On the boundary of $`V_n`$ we have $`|L_n\circ\alpha|=\lambda_n\rho_n=C_n+n+2`$, and

```math
|(f-c)-L_n\circ\alpha|\le|F\circ\alpha-L_n\circ\alpha|+|g|+|c|\le1+C_n+n .
```

By Rouché’s theorem $`f-c`$ has the same number of zeros in $`V_n`$ as $`L_n\circ\alpha`$, which is one. So $`c\in f(\Omega)`$. ∎

## 2. Several variables

*Components of automorphisms are L-atoms.* Let $`\Phi=(\alpha,f_2,\dots,f_n)`$ be an automorphism and let $`f,\alpha`$ be an ordered L-pair. By Lemma 4 (a) the function $`f\circ\Phi^{-1}`$ is bounded on $`\{|z_1|\le R\}`$ for every $`R`$. By Liouville’s theorem it does not depend on $`z_2,\dots,z_n`$. So $`f`$ is an entire function of $`\alpha`$.

*Proof of Theorem 2.* Let $`f`$ be an entire function on $`\mathbb C^n`$ such that $`f,\alpha`$ is an ordered L-pair, where $`\alpha=z_1z_2`$. By Lemma 4 (a) it is bounded on $`\{|z_1z_2|\le R\}`$ for every $`R`$. Let $`c\ne0`$. The function

```math
(t,z_3,\dots,z_n)\mapsto f(t,c/t,z_3,\dots,z_n)
```

is bounded and analytic on $`(\mathbb C\setminus\{0\})\times\mathbb C^{n-2}`$. By Riemann’s theorem on removable singularities and Liouville’s theorem it is constant. So $`f(z)=f(1,z_1z_2,0,\dots,0)`$ whenever $`z_1z_2\ne0`$, and by continuity for all $`z`$. Hence $`f=\varphi\circ\alpha`$ with the entire function $`\varphi(w)=f(1,w,0,\dots,0)`$. So $`\alpha`$ is an L-atom.

The derivative of $`\alpha`$ vanishes at the origin. So the Jacobian determinant of $`(\alpha,f_2,\dots,f_n)`$ is zero at the origin for all entire $`f_2,\dots,f_n`$, and this map is not an automorphism. ∎

*Proof of Theorem 3.* Suppose first that $`\alpha=p\circ\beta`$ with $`\deg p\ge2`$. Then $`\beta`$ is a non-constant polynomial, so it maps $`\mathbb C^n`$ onto $`\mathbb C`$. It is bounded on $`\{|\alpha|\le R\}`$ for every $`R`$, because $`|p(w)|\to\infty`$ as $`|w|\to\infty`$. By Lemma 4 (b) the pair $`\beta,\alpha`$ is an ordered L-pair. If $`\beta=\varphi\circ\alpha`$, then $`\varphi(p(w))=w`$ for all $`w\in\mathbb C`$. This is impossible because $`p`$ is not injective. So $`\alpha`$ is not an L-atom.

Now suppose that $`\alpha`$ is not of this form. If $`n=1`$, then $`\alpha`$ has degree 1, since we could take $`p=\alpha`$ and $`\beta(z)=z`$ otherwise. Then the assertion is clear. Let $`n\ge2`$. It is well known [BDN, Section 1, statement (2)] that then the polynomial $`\alpha-c`$ is irreducible for all $`c`$ outside a finite set $`\Sigma\subset\mathbb C`$. Let $`f`$ be an entire function such that $`f,\alpha`$ is an ordered L-pair. By Lemma 4 (a) it is bounded on $`\{|\alpha|\le R\}`$ for every $`R`$.

Let $`c\notin\Sigma`$. The set $`V_c=\{\alpha=c\}`$ is an irreducible affine variety. Any two points of $`V_c`$ lie on an irreducible algebraic curve in $`V_c`$ [Mu, Section 6, Lemma]. The normalization of this curve is a compact Riemann surface without finitely many points. A bounded analytic function on it extends to the compact surface and is constant. So $`f`$ is constant on $`V_c`$. Let $`\varphi(c)`$ be its value.

The function $`\varphi`$ is analytic on $`\mathbb C\setminus\Sigma`$. To see this, let $`c_0\notin\Sigma`$. Since $`\alpha-c_0`$ is irreducible, it does not divide all partial derivatives of $`\alpha`$, so the derivative of $`\alpha`$ is not zero at some point of $`V_{c_0}`$. Hence there is an analytic map $`s`$ from a neighbourhood of $`c_0`$ to $`\mathbb C^n`$ with $`\alpha\circ s=\mathrm{id}`$, and $`\varphi=f\circ s`$ near $`c_0`$. Also $`\varphi`$ is bounded near every point of $`\Sigma`$, because $`f`$ is bounded on $`\{|\alpha|\le R\}`$. So it extends to an entire function. The equation $`f=\varphi\circ\alpha`$ holds on the dense set $`\{\alpha\notin\Sigma\}`$ and so everywhere. ∎

## Remarks

1. *Critical points are not the only obstruction.* The polynomial $`\alpha=x+x^2y`$ on $`\mathbb C^2`$ has no critical points. It is not of the form $`p\circ\beta`$ with $`\deg p\ge2`$, because $`\alpha-c`$ is irreducible for $`c\ne0`$. So it is an L-atom. It is not a component of an automorphism, because its zero set $`\{x=0\}\cup\{xy=-1\}`$ is not connected.
2. *Constant functions.* If $`f`$ is constant, then it has the L-property on no sequence, and $`f,\alpha`$ is an ordered L-pair for every $`\alpha`$. This agrees with $`f=\varphi\circ\alpha`$ for constant $`\varphi`$.
3. *What is left open.* We do not describe the transcendental L-atoms on $`\mathbb C^n`$.

## Sources

- W. K. Hayman and E. F. Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200), 2018, Problems 2.56 and 5.55. The updates there say that no progress has been reported.
- [BDN] A. Bodin, P. Dèbes and S. Najib, [*Indecomposable polynomials and their spectrum*](https://arxiv.org/pdf/0811.4029), Acta Arithmetica 139 (2009), 79–100.
- [Mu] D. Mumford, *Abelian Varieties*, Oxford University Press, 1970.
