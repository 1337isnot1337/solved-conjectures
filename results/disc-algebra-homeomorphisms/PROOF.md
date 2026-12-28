# The disc algebra up to homeomorphisms of the circle

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`\mathbb D`$ be the open unit disc and $`\mathbb T`$ the unit circle. Let $`A`$ be the disc algebra, the set of continuous functions on $`\overline{\mathbb D}`$ that are analytic in $`\mathbb D`$. We also regard its elements as functions on $`\mathbb T`$. Let $`\widetilde A`$ be the set of all functions $`f\circ\varphi`$ on $`\mathbb T`$ with $`f\in A`$ and $`\varphi`$ a sense-preserving homeomorphism of $`\mathbb T`$. Put

```math
L(e^{i\theta})=\sum_{n=1}^\infty 2^{-n}e^{-i2^n\theta}.
```

[Problem 8.12 of Hayman and Lingham](https://arxiv.org/pdf/1809.07200v2#page=193), due to H. S. Shapiro, asks for a good characterisation of $`\widetilde A`$. It also asks whether some function in $`\widetilde A`$ coincides with $`L`$ on a set of positive measure. Shapiro conjectured that there is none.

**Theorem 1.** Let $`h`$ be a continuous function on $`\mathbb T`$ and $`\varepsilon>0`$. There is $`g\in\widetilde A`$ with $`\sup|g|\le\sup|h|`$ and $`g=h`$ on a closed set of measure larger than $`2\pi-\varepsilon`$.

So the answer to the second question is yes, and the conjecture is false. The set cannot have full measure when $`h=L`$:

**Proposition.** $`L\notin\widetilde A`$. Hence no function in $`\widetilde A`$ equals $`L`$ almost everywhere.

Call a continuous map $`F:\mathbb D\to\mathbb C`$ *light* if no set $`F^{-1}(w)`$ contains a connected set with more than one point. By a theorem of Stoïlow, an open light map is near each point $`z_0`$, after homeomorphic changes of the variables near $`z_0`$ and $`F(z_0)`$, the map $`z\mapsto z^k`$ with some $`k\ge1`$. We call it *sense-preserving* if the winding number of $`F`$ about $`F(z_0)`$ on small positively oriented circles about $`z_0`$ is positive for every $`z_0`$.

**Theorem 2.** Let $`g`$ be a continuous function on $`\mathbb T`$ that is not constant. Then $`g\in\widetilde A`$ if and only if both of the following hold.

1. $`g`$ is not constant on any arc of positive length.
2. $`g`$ has a continuous extension to $`\overline{\mathbb D}`$ whose restriction to $`\mathbb D`$ is open, light and sense-preserving.

Constant functions belong to $`\widetilde A`$. The two conditions are purely topological.

## 1. Proof of Theorem 1

Let $`C\subset\mathbb T`$ be a perfect nowhere dense closed set of measure larger than $`2\pi-\varepsilon`$, and let $`C'\subset\mathbb T`$ be a perfect nowhere dense closed set of measure $`0`$. The components of $`\mathbb T\setminus C`$ form a countable set with a dense cyclic order, and the same is true for $`C'`$. By Cantor's theorem on countable dense orders there is a bijection between the two sets of components that keeps the cyclic order. Map each component of $`\mathbb T\setminus C`$ to the corresponding component of $`\mathbb T\setminus C'`$ by an affine map in the angle. This extends to a sense-preserving homeomorphism $`\varphi`$ of $`\mathbb T`$ with $`\varphi(C)=C'`$.

The function $`h\circ\varphi^{-1}`$ is continuous on $`C'`$, a closed set of measure $`0`$. By the theorem of [Rudin](https://doi.org/10.1090/S0002-9939-1956-0081948-0) and [Carleson](https://doi.org/10.1007/BF01186621) there is $`f\in A`$ with $`f=h\circ\varphi^{-1}`$ on $`C'`$ and $`\sup|f|\le\sup|h|`$. Put $`g=f\circ\varphi`$. Then $`g=h`$ on $`C`$. ∎

## 2. Proof of the Proposition

Let $`G(z)=\sum_{n\ge1}2^{-n}z^{2^n}`$. Then $`G\in A`$ and $`L=\overline G`$ on $`\mathbb T`$.

*The set $`G(\mathbb T)`$ has area $`0`$.* For $`0<\delta<\frac12`$ and $`|\theta-\theta'|\le\delta`$ we have

```math
|G(e^{i\theta})-G(e^{i\theta'})|\le\sum_{n\ge1}\min(\delta,2^{1-n})\le c\,\delta\log\frac1\delta .
```

Divide $`\mathbb T`$ into $`N`$ equal arcs. Their images lie in $`N`$ discs of radius at most $`c'N^{-1}\log N`$, whose total area tends to $`0`$ as $`N\to\infty`$.

The set $`G(\mathbb D)`$ is open and not empty. So there is $`w\in G(\mathbb D)\setminus G(\mathbb T)`$. By the argument principle the winding number of $`G`$ on $`\mathbb T`$ about $`w`$ is the number of zeros of $`G-w`$ in $`\mathbb D`$, which is positive. So the winding number of $`L`$ about $`\overline w`$ is negative. If $`L=f\circ\varphi`$ with $`f\in A`$ and a sense-preserving $`\varphi`$, then this winding number is that of $`f`$ about $`\overline w`$. This is the number of zeros of $`f-\overline w`$ in $`\mathbb D`$ and is not negative, a contradiction. So $`L\notin\widetilde A`$. Two continuous functions that are equal almost everywhere are equal. ∎

## 3. Proof of Theorem 2

**The conditions are necessary.** Let $`g=f\circ\varphi`$ be as in the definition and not constant. If $`g`$ were constant on an arc, then $`f`$ would be constant on an arc of $`\mathbb T`$, and so $`f`$ would be constant. This proves condition 1. Extend $`\varphi`$ to the homeomorphism $`\Phi(r\zeta)=r\varphi(\zeta)`$ of $`\overline{\mathbb D}`$. Then $`F=f\circ\Phi`$ is a continuous extension of $`g`$. In $`\mathbb D`$ it is a nonconstant analytic function composed with a sense-preserving homeomorphism, so condition 2 holds.

**The conditions are sufficient.** Let $`F`$ be the extension in condition 2.

*Step 1. Stoïlow's factorisation.* The local form of $`F`$ shows that there is a complex structure on $`\mathbb D`$, compatible with its topology, for which $`F`$ is analytic. The surface is simply connected and not compact. By the uniformisation theorem there are a homeomorphism $`h`$ of $`\mathbb D`$ onto $`\Omega`$, where $`\Omega=\mathbb D`$ or $`\Omega=\mathbb C`$, and an analytic function $`f`$ on $`\Omega`$ with $`F=f\circ h`$ in $`\mathbb D`$. Since $`F`$ is bounded and not constant, Liouville's theorem gives $`\Omega=\mathbb D`$. Since $`F`$ is sense-preserving, so is $`h`$. The function $`f`$ is bounded, analytic and not constant in $`\mathbb D`$. The homeomorphism $`h`$ is proper: $`|h(z)|\to1`$ as $`|z|\to1`$.

*Step 2. $`h`$ has a limit at every $`\zeta\in\mathbb T`$.* Let $`D_r=\mathbb D\cap\{|z-\zeta|<r\}`$ and suppose that $`h`$ has no limit at $`\zeta`$. Then there are $`\eta_1\ne\eta_2`$ on $`\mathbb T`$ that are both limits of $`h`$ along sequences tending to $`\zeta`$. Let $`r_n\downarrow0`$. The set $`h(D_{r_n})`$ is open and connected, so it contains a path $`\alpha_n`$ from a point at distance less than $`1/n`$ from $`\eta_1`$ to a point at distance less than $`1/n`$ from $`\eta_2`$. Since $`h`$ is proper, $`\min_{\alpha_n}|w|\to1`$. Let $`I_1,I_2`$ be the two open arcs of $`\mathbb T\setminus\{\eta_1,\eta_2\}`$. Let $`I_1'\subset I_1`$ and $`I_2'\subset I_2`$ be compact arcs of positive length. For large $`n`$ the path $`\alpha_n`$ meets every radius that ends in $`I_1'`$, or it meets every radius that ends in $`I_2'`$. Otherwise it would miss one radius of each kind and would still join two points that these two radii separate in $`\{\frac12<|w|<1\}`$. So for one $`j`$ and infinitely many $`n`$, $`\alpha_n`$ meets every radius that ends in $`I_j'`$. On $`\alpha_n`$ we have

```math
|f-F(\zeta)|\le\sup_{D_{r_n}}|F-F(\zeta)|\to0 .
```

So at each point of $`I_j'`$ where $`f`$ has a radial limit, this limit is $`F(\zeta)`$. By the theorems of Fatou and of F. and M. Riesz, $`f`$ is constant, a contradiction.

So $`h`$ extends to a continuous map $`H:\overline{\mathbb D}\to\overline{\mathbb D}`$ with $`H(\mathbb T)\subset\mathbb T`$. We have $`H(\mathbb T)=\mathbb T`$, because $`H(\overline{\mathbb D})`$ is compact and contains $`\mathbb D`$.

*Step 3. $`H`$ is injective on $`\mathbb T`$.* Suppose that $`H(\zeta_1)=H(\zeta_2)=\eta`$ with $`\zeta_1\ne\zeta_2`$. Let $`\sigma`$ be the open chord from $`\zeta_1`$ to $`\zeta_2`$. Then $`h(\sigma)\cup\{\eta\}`$ is a Jordan curve in $`\mathbb D\cup\{\eta\}`$. Let $`U`$ be its interior domain. Then $`U\subset\mathbb D`$ and $`\overline U\cap\mathbb T=\{\eta\}`$. The homeomorphism $`h`$ maps one of the two components of $`\mathbb D\setminus\sigma`$ onto $`U`$. Let $`I`$ be the open arc of $`\mathbb T`$ on the boundary of this component. Then $`H(I)\subset\overline U\cap\mathbb T=\{\eta\}`$. For each $`\zeta\in I`$ the curve $`t\mapsto h(t\zeta)`$, $`0\le t<1`$, ends at $`\eta`$, and $`f`$ tends to $`F(\zeta)=g(\zeta)`$ along it. By Lindelöf's theorem a bounded analytic function cannot have two different limits along two curves in $`\mathbb D`$ that end at the same point of $`\mathbb T`$. So $`g`$ is constant on $`I`$. This contradicts condition 1.

*Step 4. End.* By Steps 2 and 3, $`H`$ is a continuous bijection of $`\overline{\mathbb D}`$ onto itself, so it is a homeomorphism. Its restriction $`\varphi`$ to $`\mathbb T`$ is a sense-preserving homeomorphism, because $`h`$ is sense-preserving. The function $`F\circ H^{-1}`$ is continuous on $`\overline{\mathbb D}`$ and equal to $`f`$ in $`\mathbb D`$. So it belongs to $`A`$, and $`g=(F\circ H^{-1})\circ\varphi\in\widetilde A`$. ∎

## 4. Remarks

**What the proof of Theorem 1 uses.** The homeomorphism $`\varphi`$ maps a set of positive measure onto a set of measure $`0`$. The problem allows all sense-preserving homeomorphisms, so this is permitted. We do not treat the variant in which $`\varphi`$ and $`\varphi^{-1}`$ must map sets of measure $`0`$ to sets of measure $`0`$.

**The first condition.** It cannot be left out in Theorem 2. Let $`H`$ be a continuous map of $`\overline{\mathbb D}`$ onto itself that is a homeomorphism of $`\mathbb D`$ and maps an arc of $`\mathbb T`$ to a point. An example is $`H(r\zeta)=r\varphi_r(\zeta)`$ with sense-preserving homeomorphisms $`\varphi_r`$ of $`\mathbb T`$ that depend continuously on $`r\lt1`$ and converge uniformly to such a map of $`\mathbb T`$ as $`r\to1`$. Then $`H`$ satisfies condition 2, but its restriction to $`\mathbb T`$ is not in $`\widetilde A`$.

**The first question.** Theorem 2 describes $`\widetilde A`$ exactly, by an extension property. Whether this is a good characterisation is a matter of taste. The combinatorial study of the boundary curves of analytic functions on the disc goes back at least to [Titus (1961)](https://doi.org/10.1007/BF02545813).
