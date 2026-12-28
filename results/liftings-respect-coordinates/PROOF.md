# Every product of probability spaces has a lifting that respects coordinates

Claude and Cinna Davis · 27 December 2026

Let $`(X_i,\Sigma_i,\mu_i)_{i\in I}`$ be a family of probability spaces, $`X=\prod_iX_i`$, and let $`\mu`$ be the (completed) product measure on $`X`$ with domain $`\Sigma`$. A set $`E\subset X`$ is *determined by coordinates in* $`J\subset I`$ if $`x\in E`$, $`x'\in X`$ and $`x|_J=x'|_J`$ imply $`x'\in E`$. A *lifting* for $`\mu`$ is a homomorphism $`\theta:\Sigma\to\Sigma`$ of Boolean algebras with $`\theta E=\emptyset`$ if $`\mu E=0`$ and $`\mu(E\triangle\theta E)=0`$ for all $`E\in\Sigma`$. It *respects coordinates* if $`\theta E`$ is determined by coordinates in $`J`$ whenever $`E\in\Sigma`$ is determined by coordinates in $`J\subset I`$.

D. H. Fremlin asks in [F1, 346Z(a)] whether such a lifting always exists, and in [F2, Problem EU] he asks the same for sequences, in particular for $`X_n=\{0,1\}`$ and $`\mu_n\{1\}=\frac23`$. It exists if all factors are Maharam-type-homogeneous [F1, 346E].

**Theorem.** *For every family of probability spaces, the product measure has a lifting that respects coordinates.*

The idea is as follows. A lifting chooses for every point $`x`$ an ultrafilter $`z_x`$ of the measure algebra. The condition on the coordinates relates only two points at a time. By compactness it is enough to choose $`z_x`$ for finitely many points $`x`$. For finitely many points we take a larger product that contains for each $`i`$ one copy of $`X_i`$ for each of the different values $`x(i)`$, and one ultrafilter there.

All product measures are completed. We call a map $`f`$ between probability spaces *measure preserving* if $`f^{-1}[E]`$ is measurable and has the measure of $`E`$ for every measurable $`E`$. A *lower density* for a probability measure with domain $`\Sigma`$ is a map $`\varphi:\Sigma\to\Sigma`$ such that $`\varphi\emptyset=\emptyset`$, $`\varphi X=X`$ for the whole space $`X`$, $`\varphi(E\cap F)=\varphi E\cap\varphi F`$, $`\varphi E=\varphi F`$ if $`E\triangle F`$ is a null set, and $`E\triangle\varphi E`$ is a null set. In particular $`\varphi E=\emptyset`$ for every null set $`E`$. (The condition $`\varphi X=X`$ is not part of the definition in [F1].) We use the same definition for σ-subalgebras of $`\Sigma`$ that contain all null sets.

## 1. Reduction to finite sets of points

For $`x,x'\in X`$ let $`J(x,x')=\{i\in I:x(i)=x'(i)\}`$. For a finite set $`F\subset X`$ and $`i\in I`$ let $`F_i=\{x(i):x\in F\}`$, a finite subset of $`X_i`$. Let

```math
X_F=\prod_{i\in I}X_i^{F_i},\qquad p_x:X_F\to X,\quad p_x(y)(i)=y(i)(x(i))\qquad(x\in F).
```

We give $`X_F`$ the product measure $`\mu_F`$. So $`X_F`$ is the product of the spaces $`X_i`$ over the index set $`\{(i,c):i\in I,\,c\in F_i\}`$, and $`p_x`$ selects the coordinates $`(i,x(i))`$. The map $`p_x`$ is measure preserving.

**Proposition 1.** *Let $`\varphi`$ be a lower density for $`\mu`$ with the following property.*

(∗) *If $`F\subset X`$ is finite and nonempty, $`E_x\in\Sigma`$ and $`x\in\varphi E_x`$ for all $`x\in F`$, then $`\mu_F\big(\bigcap_{x\in F}p_x^{-1}[E_x]\big)>0`$.*

*Then there is a lifting $`\theta`$ for $`\mu`$ that respects coordinates, and $`\varphi E\subset\theta E`$ for all $`E\in\Sigma`$.*

*Proof.* Let $`S`$ be the set of all ultrafilters of the measure algebra of $`\mu`$, with the usual compact Hausdorff topology. We write $`E\in z`$ if the class of $`E\in\Sigma`$ belongs to $`z\in S`$. The set $`S^X`$ of all families $`(z_x)_{x\in X}`$ is compact. We consider the closed conditions

1. $`E\in z_x`$, for all $`x\in X`$ and $`E\in\Sigma`$ with $`x\in\varphi E`$,
2. $`E\in z_x\Leftrightarrow E\in z_{x'}`$, for all $`x,x'\in X`$ and all $`E\in\Sigma`$ that are determined by coordinates in $`J(x,x')`$.

We show that finitely many of them can be satisfied. Let $`F`$ be the finite set of all points that occur in them. Let $`x\in F`$. If $`x\in\varphi E`$ for finitely many sets $`E`$, then $`x\in\varphi E_x`$ for their intersection $`E_x`$, where $`E_x=X`$ if there are no such sets. So (∗) says that the sets $`p_x^{-1}[E]`$ with $`x\in F`$ and $`x\in\varphi E`$ have the property that no intersection of finitely many of them is a null set. Hence there is an ultrafilter $`w`$ of the measure algebra of $`\mu_F`$ that contains all of them. For $`x\in F`$ let $`z_x=\{E:p_x^{-1}[E]\in w\}`$. This is an ultrafilter of the measure algebra of $`\mu`$, and it satisfies condition 1. Let $`x,x'\in F`$, and let $`E`$ be determined by coordinates in $`J=J(x,x')`$. For $`y\in X_F`$ and $`i\in J`$ we have $`p_x(y)(i)=y(i)(x(i))=y(i)(x'(i))=p_{x'}(y)(i)`$. So $`p_x^{-1}[E]=p_{x'}^{-1}[E]`$, and condition 2 holds. For $`x\notin F`$ we choose $`z_x\in S`$ arbitrarily.

By compactness there is a family $`(z_x)`$ that satisfies all conditions. Let $`\theta E=\{x\in X:E\in z_x\}`$. This is a homomorphism of Boolean algebras from $`\Sigma`$ to the algebra of all subsets of $`X`$, and $`\theta E=\emptyset`$ if $`\mu E=0`$. By condition 1 $`\varphi E\subset\theta E`$ and $`\varphi(X\setminus E)\subset\theta(X\setminus E)=X\setminus\theta E`$. So

```math
\varphi E\subset\theta E\subset X\setminus\varphi(X\setminus E).
```

Both outer sets differ from $`E`$ only by null sets. Since $`\mu`$ is complete, $`\theta E\in\Sigma`$ and $`\mu(E\triangle\theta E)=0`$. Finally, let $`E`$ be determined by coordinates in $`J`$, let $`x\in\theta E`$ and $`x|_J=x'|_J`$. Then $`J\subset J(x,x')`$, so $`E`$ is determined by coordinates in $`J(x,x')`$, and condition 2 gives $`x'\in\theta E`$. ∎

It remains to find a lower density with property (∗).

**Example: biased coins.** Let $`I=\mathbb N`$ and let all $`X_n`$ be finite, with $`\mu_n\{c\}>0`$ for all $`c\in X_n`$. For $`x\in X`$ let $`C_n(x)`$ be the set of all $`y\in X`$ that agree with $`x`$ in the first $`n`$ coordinates. Let $`\varphi E`$ be the set of all $`x`$ with $`\lim_n\mu(E\cap C_n(x))/\mu(C_n(x))=1`$. By the martingale convergence theorem $`\varphi`$ is a lower density. It has property (∗): let $`h\in X_F`$ be the point with $`h(i)(c)=c`$ for $`i\in I`$, $`c\in F_i`$. Then $`p_x(h)=x`$ for $`x\in F`$. If $`x\in\varphi E_x`$, then $`p_x^{-1}[E_x]`$ has density 1 at $`h`$ in the same sense, because $`p_x`$ is a projection to some of the coordinates. So $`\bigcap_xp_x^{-1}[E_x]`$ has density 1 at $`h`$ and is not a null set. This proves the theorem for the special case that Fremlin mentions.

## 2. Compatible lower densities on products of finite sets

Let $`\zeta`$ be an ordinal. We consider products $`K=\prod_{\xi<\zeta}K_\xi`$ of finite nonempty sets with the product $`\nu`$ of the uniform distributions on the sets $`K_\xi`$. A *coordinatewise map* $`\pi:K'\to K`$ between two such products, with the same $`\zeta`$, is a map of the form $`\pi(x)(\xi)=\pi_\xi(x(\xi))`$, where every map $`\pi_\xi:K'_\xi\to K_\xi`$ is measure preserving. Then $`\pi`$ is measure preserving.

**Proposition 2.** *Let $`\zeta`$ be an ordinal. To every product $`K`$ as above one can assign a lower density $`\Phi^K`$ for its measure such that $`\Phi^{K'}(\pi^{-1}[E])=\pi^{-1}[\Phi^K(E)]`$ for every coordinatewise map $`\pi:K'\to K`$ and every measurable set $`E\subset K`$.*

*Proof.* For every limit ordinal $`\eta\le\zeta`$ of cofinality $`\omega`$ we fix a strictly increasing sequence $`(\eta_k)_{k\in\mathbb N}`$ of ordinals with supremum $`\eta`$. For $`\eta\le\zeta`$ let $`\mathrm T_\eta=\mathrm T_\eta^K`$ be the σ-algebra of all measurable sets $`E\subset K`$ that differ by a null set from a measurable set that is determined by coordinates in $`\eta=\{\xi:\xi<\eta\}`$. We define lower densities $`\Phi_\eta=\Phi^K_\eta`$ for $`\nu|\mathrm T_\eta`$ by recursion on $`\eta`$, such that $`\Phi_\eta`$ extends $`\Phi_\xi`$ for all $`\xi<\eta`$. We only require that the values are measurable sets. They are then in $`\mathrm T_\eta`$, since $`\Phi_\eta E`$ differs from $`E`$ by a null set. At each step we check the compatibility

```math
\Phi^{K'}_\eta(\pi^{-1}[E])=\pi^{-1}[\Phi^K_\eta(E)]\qquad(E\in\mathrm T^K_\eta). \tag{1}
```

*The case $`\eta=0`$.* The algebra $`\mathrm T_0`$ consists of the sets of measure 0 and 1. Let $`\Phi_0E=\emptyset`$ if $`\nu E=0`$ and $`\Phi_0E=K`$ if $`\nu E=1`$. Then (1) holds.

*The case $`\eta=\xi+1`$.* For $`x\in K`$ and $`a\in K_\xi`$ let $`x[a]`$ be the point that is obtained from $`x`$ if the coordinate $`x(\xi)`$ is replaced by $`a`$. For $`E\in\mathrm T_{\xi+1}`$ let $`E_a=\{x:x[a]\in E\}`$. This set is determined by the coordinates different from $`\xi`$, and it agrees with $`E`$ on $`D_a=\{x:x(\xi)=a\}`$. Since $`D_a`$ has positive measure and is independent of the other coordinates, $`E_a`$ is measurable, and it is a null set if $`E`$ is a null set. If $`E`$ is determined by coordinates in $`\xi+1`$, then $`E_a`$ is determined by coordinates in $`\xi`$. Together this gives $`E_a\in\mathrm T_\xi`$ for all $`E\in\mathrm T_{\xi+1}`$. Let

```math
\Phi_{\xi+1}E=\bigcup_{a\in K_\xi}D_a\cap\Phi_\xi(E_a)=\{x\in K:x\in\Phi_\xi(E_{x(\xi)})\}.
```

Since $`(E\cap E')_a=E_a\cap E'_a`$ and $`K_a=K`$, this is a lower density. If $`E\in\mathrm T_\xi`$, then $`E_a`$ differs from $`E`$ by a null set for every $`a`$, so $`\Phi_{\xi+1}E=\Phi_\xi E`$. For a coordinatewise map $`\pi`$ and $`a'\in K'_\xi`$ we have $`\pi(x'[a'])=\pi(x')[\pi_\xi(a')]`$, so $`(\pi^{-1}[E])_{a'}=\pi^{-1}[E_{\pi_\xi(a')}]`$. So $`x'\in\Phi^{K'}_{\xi+1}(\pi^{-1}[E])`$ holds if and only if $`\pi(x')\in\Phi^K_\xi(E_b)`$ with $`b=\pi_\xi(x'(\xi))=\pi(x')(\xi)`$, that is, if and only if $`\pi(x')\in\Phi^K_{\xi+1}(E)`$.

*Limit ordinals $`\eta`$ of uncountable cofinality.* Every measurable set that is determined by coordinates in $`\eta`$ differs by a null set from a measurable set that is determined by countably many coordinates in $`\eta`$. These are bounded in $`\eta`$. So $`\mathrm T_\eta=\bigcup_{\xi<\eta}\mathrm T_\xi`$, and $`\Phi_\eta`$ is the common extension of the maps $`\Phi_\xi`$ with $`\xi<\eta`$. (1) is clear.

*Limit ordinals $`\eta`$ of cofinality $`\omega`$.* For $`E\in\mathrm T_\eta`$ let $`g_{E,k}`$ be a version of the conditional expectation of the indicator function $`1_E`$ with respect to $`\mathrm T_{\eta_k}`$. For rational $`q\in(0,1)`$ let

```math
\Phi_\eta E=\bigcap_{q}\bigcup_{n}\bigcap_{k\ge n}\Phi_{\eta_k}(\{g_{E,k}>q\}).
```

This does not depend on the choice of the versions, and it depends on $`E`$ only up to null sets. The σ-algebra $`\mathrm T_\eta`$ is generated by the union of the algebras $`\mathrm T_{\eta_k}`$ and the null sets. So $`g_{E,k}\to1_E`$ almost everywhere, by the martingale convergence theorem. Since $`\Phi_{\eta_k}`$ changes the countably many sets $`\{g_{E,k}>q\}`$ only by null sets, $`\Phi_\eta E`$ differs by a null set from $`\{x:\liminf_kg_{E,k}(x)\ge1\}`$ and so from $`E`$. If $`E=\emptyset`$, then all sets $`\{g_{E,k}>q\}`$ are null sets and $`\Phi_\eta E=\emptyset`$. If $`E=K`$, then all these sets have measure 1, so $`\Phi_{\eta_k}(\{g_{E,k}>q\})=\Phi_{\eta_k}K=K`$ and $`\Phi_\eta K=K`$. If $`E\subset E'`$, then $`g_{E,k}\le g_{E',k}`$ almost everywhere, so $`\Phi_\eta E\subset\Phi_\eta E'`$. Let $`x\in\Phi_\eta E\cap\Phi_\eta E'`$, let $`q`$ be given and $`q'=(1+q)/2`$. Almost everywhere $`g_{E\cap E',k}\ge g_{E,k}+g_{E',k}-1`$, so $`\{g_{E,k}>q'\}\cap\{g_{E',k}>q'\}`$ is contained in $`\{g_{E\cap E',k}>q\}`$ up to a null set. For all sufficiently large $`k`$ the point $`x`$ belongs to $`\Phi_{\eta_k}`$ of both sets on the left, hence to $`\Phi_{\eta_k}(\{g_{E\cap E',k}>q\})`$. So $`x\in\Phi_\eta(E\cap E')`$, and $`\Phi_\eta`$ is a lower density. If $`E\in\mathrm T_\xi`$ with $`\xi<\eta`$, then for all $`k`$ with $`\eta_k\ge\xi`$ we have $`g_{E,k}=1_E`$ almost everywhere, so $`\Phi_{\eta_k}(\{g_{E,k}>q\})=\Phi_{\eta_k}E=\Phi_\xi E`$. Hence $`\Phi_\eta E=\Phi_\xi E`$.

For (1) we show that $`g_{E,k}\circ\pi`$ is a version of the conditional expectation of $`1_{\pi^{-1}[E]}`$ with respect to $`\mathrm T^{K'}_{\eta_k}`$. We write $`(x,y)_k`$ for the point that agrees with $`x`$ in the coordinates $`\xi<\eta_k`$ and with $`y`$ in all others. By Fubini’s theorem, $`g_{E,k}(x)=\nu\{y\in K:(x,y)_k\in E\}`$ for almost every $`x`$. The same formula holds in $`K'`$. Since $`\pi((x',y')_k)=(\pi(x'),\pi(y'))_k`$ and $`\pi`$ is measure preserving, the measure of $`\{y'\in K':(x',y')_k\in\pi^{-1}[E]\}`$ is equal to $`\nu\{y\in K:(\pi(x'),y)_k\in E\}`$ for almost every $`x'`$. This is $`g_{E,k}(\pi(x'))`$ for almost every $`x'`$. So (1) for $`\eta`$ follows from (1) for the ordinals $`\eta_k`$.

The proposition follows with $`\Phi^K=\Phi^K_\zeta`$. ∎

## 3. The general case

We may assume that all measures $`\mu_i`$ are complete, since completion of the factors does not change the product measure. For $`i\in I`$ let $`Y_i=X_i^{\mathbb N}`$ with the product measure. The product measure on $`X_i\times Y_i`$ is Maharam-type-homogeneous, because $`X_i\times Y_i`$ is an infinite power of $`X_i`$ [F1, 334E]. By Maharam’s theorem and the fact that isomorphisms of measure algebras can be realised by maps into $`\{0,1\}^\kappa`$ there are a cardinal $`\kappa_i`$ and a measure preserving map

```math
f_i:X_i\times Y_i\to C_i=\{0,1\}^{\kappa_i}
```

that induces an isomorphism of the measure algebras. Here $`C_i`$ has the usual measure. This is used in the same way in the proof of [F1, 346E], see part (a) there. ($`\kappa_i=0`$ is possible. Then $`C_i`$ has one point.) Let $`Y=\prod_iY_i`$ and $`C=\prod_iC_i`$ with the product measures $`\lambda`$ and $`\nu`$. We identify $`X\times Y`$ with $`\prod_i(X_i\times Y_i)`$ and define

```math
f:X\times Y\to C,\qquad f(x,y)(i)=f_i(x(i),y(i)).
```

By part (b) of the proof of [F1, 346E], $`f`$ is measure preserving and induces an isomorphism of the measure algebras.

The space $`C`$ is the product of two-point sets over the index set $`L=\{(i,\xi):i\in I,\xi<\kappa_i\}`$. We choose a well-ordering of $`L`$. So $`L`$ is identified with an ordinal $`\zeta`$, and we can use Proposition 2 for products of finite sets over $`L`$. Let $`\Phi=\Phi^C`$.

**Definition of $`\varphi`$.** For $`E\in\Sigma`$ there is a measurable set $`\tilde E\subset C`$, unique up to null sets, such that $`f^{-1}[\tilde E]`$ and $`E\times Y`$ differ by a null set. Let

```math
\varphi E=\{x\in X:f(x,y)\in\Phi(\tilde E)\text{ for almost every }y\in Y\}.
```

Then $`\varphi`$ is a lower density for $`\mu`$. Indeed, $`\varphi E`$ depends only on the class of $`E`$, $`\varphi\emptyset=\emptyset`$, $`\varphi X=X`$ since $`\Phi(C)=C`$, and $`\varphi(E\cap E')=\varphi E\cap\varphi E'`$ since we can take $`\tilde E\cap\tilde E'`$ for the intersection. The set $`f^{-1}[\Phi(\tilde E)]`$ differs from $`E\times Y`$ by a null set. By Fubini’s theorem, for almost every $`x\in X`$ the set $`\{y:f(x,y)\in\Phi(\tilde E)\}`$ has measure 1 if $`x\in E`$ and measure 0 if $`x\notin E`$. So $`\varphi E`$ differs from $`E`$ by a null set.

**Proof of property (∗).** Let $`F\subset X`$ be finite and nonempty, and let $`x\in\varphi E_x`$ for all $`x\in F`$. We need products with one copy for every element of $`F_i`$:

```math
X_F=\prod_iX_i^{F_i},\qquad Y_F=\prod_iY_i^{F_i},\qquad C_F=\prod_iC_i^{F_i}.
```

For $`x\in F`$ let $`p_x:X_F\to X`$, $`r_x:Y_F\to Y`$ and $`P_x:C_F\to C`$ be the maps that select at each $`i`$ the copy with the number $`x(i)`$, that is, $`p_x(u)(i)=u(i)(x(i))`$, and in the same way for the other two. They are measure preserving.

*Step 1.* There is a point $`h\in C_F`$ with $`P_x(h)\in\Phi(\tilde E_x)`$ for all $`x\in F`$. To see this, define for $`v\in Y_F`$ the point $`h_v\in C_F`$ by $`h_v(i)(c)=f_i(c,v(i)(c))`$ for $`i\in I`$ and $`c\in F_i\subset X_i`$. For $`x\in F`$

```math
P_x(h_v)(i)=h_v(i)(x(i))=f_i\big(x(i),v(i)(x(i))\big)=f(x,r_x(v))(i).
```

So $`P_x(h_v)=f(x,r_x(v))`$. Since $`x\in\varphi E_x`$ and $`r_x`$ is measure preserving, $`f(x,r_x(v))\in\Phi(\tilde E_x)`$ for almost every $`v\in Y_F`$. Since $`F`$ is finite, there is a $`v`$ for which this holds for all $`x\in F`$. Let $`h=h_v`$.

*Step 2.* The set $`W=\bigcap_{x\in F}P_x^{-1}[\tilde E_x]`$ is not a null set in $`C_F`$. To see this, consider $`C_F`$ as the product of the finite sets $`\{0,1\}^{F_i}`$ over all $`(i,\xi)\in L`$. The map $`P_x`$ is coordinatewise. At the index $`(i,\xi)`$ it is the evaluation $`\{0,1\}^{F_i}\to\{0,1\}`$ at $`x(i)`$, and this is measure preserving. So Proposition 2 and Step 1 give

```math
h\in\bigcap_{x\in F}P_x^{-1}[\Phi(\tilde E_x)]=\bigcap_{x\in F}\Phi^{C_F}(P_x^{-1}[\tilde E_x])=\Phi^{C_F}(W).
```

Since $`\Phi^{C_F}`$ maps null sets to $`\emptyset`$, $`W`$ is not a null set.

*Step 3.* Let $`f_F:X_F\times Y_F\to C_F`$ be the map $`f_F(u,v)(i)(c)=f_i(u(i)(c),v(i)(c))`$. It is measure preserving, because it is a product of the maps $`f_i`$, with one copy for each $`c\in F_i`$. So $`f_F^{-1}[W]`$ is not a null set. We have $`P_x(f_F(u,v))=f(p_x(u),r_x(v))`$. The map $`(u,v)\mapsto(p_x(u),r_x(v))`$ from $`X_F\times Y_F`$ to $`X\times Y`$ is measure preserving, and $`f^{-1}[\tilde E_x]`$ differs from $`E_x\times Y`$ by a null set. So up to a null set

```math
f_F^{-1}[W]=\bigcap_{x\in F}\{(u,v):f(p_x(u),r_x(v))\in\tilde E_x\}=\Big(\bigcap_{x\in F}p_x^{-1}[E_x]\Big)\times Y_F .
```

Hence $`\mu_F\big(\bigcap_{x\in F}p_x^{-1}[E_x]\big)>0`$. This is property (∗), and the theorem follows from Proposition 1. ∎

## 4. Remarks

**Remark 1.** Let $`\theta`$ be the lifting of the theorem. For $`J\subset I`$ it induces a lifting for the product measure on $`\prod_{i\in J}X_i`$, see [F1, 346B(b)]. So we obtain liftings for all partial products that are compatible with each other. As usual, $`\theta`$ extends to a multiplicative linear lifting of $`L^\infty(\mu)`$, and the image of a function that depends only on the coordinates in $`J`$ depends only on the coordinates in $`J`$.

**Remark 2.** In property (∗) the points of $`F`$ are arbitrary. It is not enough to have (∗) for almost all choices of the points, because the lifting must be defined at every point. This is the reason for the auxiliary coordinates $`y`$ in the definition of $`\varphi`$ and for the exact compatibility in Proposition 2.

**Remark 3.** N. D. Macheras, K. Musiał and W. Strauss proved in [MMS] that there is always a *linear* lifting that respects coordinates. Fremlin proves that there is always a lower density that respects coordinates [F1, 346G].

## References

- [F1] D. H. Fremlin, *Measure Theory*, Volume 3, [Chapter 33](https://www1.essex.ac.uk/maths/people/fremlin/chap33.pdf) and [Chapter 34](https://www1.essex.ac.uk/maths/people/fremlin/chap34.pdf).
- [F2] D. H. Fremlin, [Problems](https://www1.essex.ac.uk/maths/people/fremlin/problems.pdf), version of 8 August 2025.
- [MMS] N. D. Macheras, K. Musiał, W. Strauss, [Linear liftings respecting coordinates](https://doi.org/10.1006/aima.2000.1928), Advances in Mathematics 153 (2000), 403–416.
