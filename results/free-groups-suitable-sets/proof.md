# Suitable sets in free topological groups on compact spaces

Claude and Cinna Davis

A subset $`S`$ of a topological group $`G`$ with neutral element $`e`$ is *suitable* if it is discrete, $`S\cup\{e\}`$ is closed in $`G`$, and the subgroup $`\langle S\rangle`$ is dense in $`G`$. For a compact Hausdorff space $`X`$ let $`F(X)`$ and $`A(X)`$ be the free topological group and the free abelian topological group on $`X`$. Okunev and Tkachenko write $`\mathcal C_f`$ for the class of all spaces $`X`$ such that $`F(X)`$ has a suitable set. In [Tkachenko's survey](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=41) (Topology Proc. 22 (1997), p. 572) the following problems are open.

- **Problem 4.1.** Does every scattered compact space belong to $`\mathcal C_f`$? Is every compact space of cardinality less than $`\mathfrak c`$ in $`\mathcal C_f`$?
- **Problem 4.2.** Does every Eberlein (Corson) compact space belong to $`\mathcal C_f`$?
- **Problem 4.3.** Does $`\mathcal C_f`$ contain the class of linearly ordered compact spaces?

**Theorem 1.** There is a scattered compact space $`X`$ of cardinality $`\mathfrak c`$ such that neither $`F(X)`$ nor $`A(X)`$ has a suitable set. Its third Cantor–Bendixson derivative is empty.

**Theorem 2.** It is independent of ZFC whether every compact space of cardinality less than $`\mathfrak c`$ belongs to $`\mathcal C_f`$.

**Theorem 3.** Let $`X`$ be the set $`[0,1]^{\omega_1}`$ with the lexicographic order. This is a connected compact ordered space, and neither $`F(X)`$ nor $`A(X)`$ has a suitable set.

**Theorem 4.** If $`X`$ is a Corson compact space, then $`F(X)`$ and $`A(X)`$ have suitable sets.

Theorems 1, 3 and 4 are proved in ZFC. So the answer to Problem 4.3 and to the first question in Problem 4.1 is no, the second question in Problem 4.1 is undecidable, and the answer to Problem 4.2 is yes. Recall that every Eberlein compact space is a Corson compact space.

## 1. Preliminaries

Let $`X`$ be compact. Write an element of $`A(X)`$ as $`s=\sum_{x\in X}s(x)x`$ with integers $`s(x)`$, and let $`\mathrm{supp}\,s=\{x:s(x)\ne0\}`$, a finite set. Let $`A_n(X)`$ be the set of all $`s`$ with $`\sum|s(x)|\le n`$. Every continuous map $`f`$ of $`X`$ to an abelian topological group $`H`$ extends to a continuous homomorphism $`\hat f:A(X)\to H`$, $`\hat f(s)=\sum s(x)f(x)`$. We use two cases. If $`C\subset X`$ is open and closed, its indicator function gives $`\chi_C:A(X)\to\mathbb Z`$, $`\chi_C(s)=\sum_{x\in C}s(x)`$. The other case is $`H=\mathbb T=\mathbb R/\mathbb Z`$.

**Lemma 1.** Let $`X`$ be compact and suppose that $`F(X)`$ or $`A(X)`$ has a suitable set. Then there are sets $`S_n\subset A_n(X)`$, $`n\ge1`$, with union $`S`$, such that $`\langle S\rangle`$ is dense in $`A(X)`$ and the following holds. If $`\varphi`$ is a continuous homomorphism from $`A(X)`$ to a topological group and $`V`$ is a neighborhood of the neutral element, then $`\varphi(s)\in V`$ for all but finitely many $`s\in S_n`$, for every $`n`$.

*Proof.* Let $`R`$ be a suitable set in $`F(X)`$ and let $`F_n(X)`$ be the set of all products of at most $`n`$ elements of $`X\cup X^{-1}`$. It is compact. So $`K_n=(R\cup\{e\})\cap F_n(X)`$ is compact, and all its points except possibly $`e`$ are isolated in it. Hence $`K_n\setminus W`$ is finite for every neighborhood $`W`$ of $`e`$. Let $`S_n`$ be the image of $`R\cap F_n(X)`$ under the canonical continuous surjective homomorphism $`F(X)\to A(X)`$. The case of $`A(X)`$ is the same without the last step. $`\square`$

We call such an $`S=\bigcup S_n`$ a *thin* set for $`X`$. To prove that neither $`F(X)`$ nor $`A(X)`$ has a suitable set, we show that $`X`$ has no thin set.

**Lemma 2.** Let $`S=\bigcup S_n`$ be a thin set for $`X`$ and let $`C\subset X`$ be nonempty, open and closed. Then $`\{s\in S_n:\chi_C(s)\ne0\}`$ is finite for every $`n`$, and $`\{s\in S:\chi_C(s)\neq0\}`$ is countable and not empty.

*Proof.* The first claim is Lemma 1 for $`\varphi=\chi_C`$ and $`V=\{0\}`$. If $`\chi_C`$ vanished on $`S`$, it would vanish on $`A(X)`$, but $`\chi_C(x)=1`$ for $`x\in C`$. $`\square`$

If $`N`$ is a set and $`\mathcal A`$ is a family of infinite countable subsets of $`N`$ with pairwise finite intersections, let $`X(N,\mathcal A)=N\cup\{p_A:A\in\mathcal A\}\cup\{\infty\}`$. The points of $`N`$ are isolated, the sets $`\{p_A\}\cup A\setminus F`$ with $`F`$ finite are the basic neighborhoods of $`p_A`$, and $`X(N,\mathcal A)`$ is the one-point compactification of the locally compact Hausdorff space $`N\cup\{p_A:A\in\mathcal A\}`$. The space is compact and scattered, and its third derivative is empty. The sets $`\{q\}`$ for $`q\in N`$ and $`U_A=\{p_A\}\cup A`$ for $`A\in\mathcal A`$ are open and closed.

## 2. Proof of Theorem 1

Let $`N`$ be the set of all functions $`q:\beta\to\omega_1`$ where $`\beta\lt\omega_1`$ is a successor ordinal. For a limit ordinal $`\lambda\lt\omega_1`$ let $`\mathcal B_\lambda`$ be a maximal family of sets with pairwise finite intersections among the cofinal subsets of $`\lambda`$ which have order type $`\omega`$ and consist of successor ordinals. It exists by Zorn's lemma. For $`t:\lambda\to\omega_1`$ and $`B\in\mathcal B_\lambda`$ put

```math
 A(t,B)=\{t|_\beta:\beta\in B\}\subset N ,
```

and let $`\mathcal A`$ be the family of all these sets.

*The intersections are finite.* If $`t|_\beta=t'|_{\beta'}`$, then $`\beta=\beta'`$. Consider $`A(t,B)\cap A(t',B')`$ with $`B\in\mathcal B_\lambda`$ and $`B'\in\mathcal B_{\lambda'}`$. If $`\lambda\lt\lambda'`$, then $`B'\cap\lambda`$ is finite. If $`\lambda=\lambda'`$ and $`t\ne t'`$, then $`t`$ and $`t'`$ have equal restrictions to $`\beta`$ only for $`\beta`$ below some fixed ordinal less than $`\lambda`$, and $`B`$ has only finitely many elements there. If $`t=t'`$ and $`B\ne B'`$, then $`B\cap B'`$ is finite.

Let $`X=X(N,\mathcal A)`$. Since $`\omega_1^{\omega}=\mathfrak c`$, we have $`|N|=|\mathcal A|=|X|=\mathfrak c`$.

Suppose that $`S=\bigcup S_n`$ is a thin set for $`X`$. For $`q\in N`$ let $`S(q)=\{s\in S:s(q)\ne0\}`$. By Lemma 2 this set is countable and not empty.

*A branch.* We define $`b:\omega_1\to\omega_1`$ by recursion such that, with $`q_\beta=b|_\beta`$ for successor ordinals $`\beta`$, no $`s\in S`$ satisfies $`s(q_\beta)\ne0`$ and $`s(q_\gamma)\ne0`$ for two different $`\beta,\gamma`$. Suppose that $`b|_\alpha`$ is defined. The union of all $`S(q_\beta)`$ for successor ordinals $`\beta\le\alpha`$ is countable, and so is the set of all points in the supports of its elements. The functions on $`\alpha+1`$ which extend $`b|_\alpha`$ form an uncountable set. We can therefore choose $`b(\alpha)`$ such that $`q_{\alpha+1}`$ is in none of these supports.

*The contradiction.* For each successor ordinal $`\beta\lt\omega_1`$ choose $`s_\beta\in S(q_\beta)`$. These elements are pairwise different. There are $`n`$ and an uncountable set $`J`$ of successor ordinals with $`s_\beta\in S_n`$ for $`\beta\in J`$. Each $`s_\beta`$ has finite support, so there is $`g(\beta)\lt\omega_1`$ such that $`\lambda\lt g(\beta)`$ whenever $`t:\lambda\to\omega_1`$ and $`p_{A(t,B)}\in\mathrm{supp}\,s_\beta`$ for some $`B`$. Choose a limit ordinal $`\lambda\lt\omega_1`$ such that $`J\cap\lambda`$ is cofinal in $`\lambda`$ and $`g(\beta)\lt\lambda`$ for all successor ordinals $`\beta\lt\lambda`$. Let $`B_0\subset J\cap\lambda`$ be cofinal in $`\lambda`$ and of order type $`\omega`$. As $`\mathcal B_\lambda`$ is maximal, some $`B\in\mathcal B_\lambda`$ has infinite intersection with $`B_0`$. Let $`A=A(b|_\lambda,B)=\{q_\gamma:\gamma\in B\}`$. For $`\beta\in B\cap B_0`$ we have $`s_\beta(p_A)=0`$ since $`\lambda\gt g(\beta)`$, and $`s_\beta(q_\gamma)=0`$ for all $`\gamma\in B\setminus\{\beta\}`$. So

```math
 \chi_{U_A}(s_\beta)=s_\beta(p_A)+\sum_{\gamma\in B}s_\beta(q_\gamma)=s_\beta(q_\beta)\ne0 .
```

This holds for infinitely many different elements $`s_\beta`$ of $`S_n`$ and contradicts Lemma 2. $`\square`$

## 3. Proof of Theorem 2

If the continuum hypothesis holds, a compact space of cardinality less than $`\mathfrak c`$ is countable. Hence it is separable and belongs to $`\mathcal C_f`$ ([Theorem 2.1.1](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=19) of the survey). It remains to find a model with a compact space $`X\notin\mathcal C_f`$ of cardinality $`\omega_1\lt\mathfrak c`$. Consider the following statement.

> (P) There are cofinal sets $`A_\delta\subset\delta`$ of order type $`\omega`$, for the limit ordinals $`\delta\lt\omega_1`$, such that for every family of pairwise disjoint finite sets $`E_\xi\subset\omega_1`$ with chosen elements $`e_\xi\in E_\xi`$, $`\xi\lt\omega_1`$, there is $`\delta`$ such that $`E_\xi\subset\delta`$ and $`A_\delta\cap E_\xi=\{e_\xi\}`$ for infinitely many $`\xi`$.

**Lemma 3.** If (P) holds, then $`X=X(\omega_1,\{A_\delta\})`$ is not in $`\mathcal C_f`$.

*Proof.* The sets $`A_\delta`$ have pairwise finite intersections. Write $`p_\delta`$ for $`p_{A_\delta}`$. Suppose that $`S=\bigcup S_n`$ is a thin set for $`X`$. For $`\alpha\lt\omega_1`$ let $`S(\alpha)=\{s\in S:s(\alpha)\ne0\}`$, and let $`S(p_\delta)`$ be defined in the same way. The sets $`S(\alpha)`$ are countable and not empty by Lemma 2. The sets $`S(p_\delta)`$ are countable too. Indeed, by Lemma 2 all but countably many $`s\in S(p_\delta)`$ satisfy $`\chi_{U_{A_\delta}}(s)=0`$, and then $`s\in S(\alpha)`$ for some $`\alpha\in A_\delta`$. For $`s\in S`$ let $`E(s)`$ be the finite set of all $`\alpha`$ with $`s(\alpha)\ne0`$ and all $`\delta`$ with $`s(p_\delta)\neq0`$. By the above, for each $`\alpha`$ only countably many $`s\in S`$ have $`\alpha\in E(s)`$. So we can choose recursively $`e_\xi\lt\omega_1`$ and $`s_\xi\in S(e_\xi)`$ for $`\xi\lt\omega_1`$ such that the sets $`E(s_\xi)`$ are pairwise disjoint. We only have to take $`e_\xi`$ outside $`E(s)`$ for all $`s\in S`$ such that $`E(s)`$ meets $`E(s_\eta)`$ for some $`\eta\lt\xi`$. These are countably many $`s`$. After passing to an uncountable subset and renumbering, all $`s_\xi`$ are in one $`S_n`$. Apply (P) to the sets $`E_\xi=E(s_\xi)`$. For infinitely many $`\xi`$ we have $`E_\xi\subset\delta`$, so $`s_\xi(p_\delta)=0`$, and $`A_\delta\cap E_\xi=\{e_\xi\}`$, so $`\chi_{U_{A_\delta}}(s_\xi)=s_\xi(e_\xi)\ne0`$. This contradicts Lemma 2. $`\square`$

**Lemma 4.** Let $`\kappa\ge\omega_1`$ be a cardinal. If one adds $`\kappa`$ Cohen reals $`r_\delta:\omega\to\omega`$, $`\delta\lt\kappa`$, with finite conditions to a model $`V`$ of ZFC, then (P) holds in the extension.

*Proof.* Let $`\Lambda`$ be the set of all $`\delta\lt\omega_1`$ which are limits of limit ordinals. In $`V`$ choose for every $`\delta\in\Lambda`$ ordinals $`0=\delta_0\lt\delta_1\lt\cdots`$ with supremum $`\delta`$ such that all intervals $`[\delta_k,\delta_{k+1})`$ are infinite, and enumerate each of these intervals in type $`\omega`$. In the extension let $`A_\delta=\{a_0,a_1,\dots\}`$, where $`a_k`$ is the element of $`[\delta_k,\delta_{k+1})`$ with number $`r_\delta(k)`$. For limit ordinals $`\delta\notin\Lambda`$ let $`A_\delta`$ be any cofinal subset of order type $`\omega`$.

Let $`E_\xi`$ and $`e_\xi`$ be given in the extension as in (P). Since the forcing satisfies the countable chain condition, there are in $`V`$ countable sets $`C_\xi\subset\kappa`$ such that $`(E_\xi,e_\xi)`$ is in the model generated by the reals $`r_\gamma`$, $`\gamma\in C_\xi`$, and such that, for each $`\delta`$, the sequence $`\langle(E_\xi,e_\xi):\xi\lt\delta\rangle`$ is in the model generated by the reals with index in $`\bigcup_{\xi\lt\delta}C_\xi`$. Take for $`C_\xi`$ all indices which occur in a fixed name for $`(E_\xi,e_\xi)`$, with the names chosen in $`V`$ as a sequence. As the $`E_\xi`$ are disjoint, only countably many of them meet a given countable ordinal. So there is $`\delta\in\Lambda`$ such that

- $`E_\xi\subset\delta`$ and $`C_\xi\cap\omega_1\subset\delta`$ for all $`\xi\lt\delta`$, and
- for every $`\zeta\lt\delta`$ there is $`\zeta'\lt\delta`$ with $`E_\xi\cap\zeta=\varnothing`$ for all $`\xi\ge\zeta'`$.

Indeed, each condition holds for all $`\delta`$ in a closed unbounded set. Let $`W`$ be the model generated by all $`r_\gamma`$ with $`\gamma\ne\delta`$. It contains $`\langle(E_\xi,e_\xi):\xi\lt\delta\rangle`$, and $`r_\delta`$ is Cohen generic over $`W`$. Let a finite condition $`r_\delta|_k`$ and a finite set $`Z\subset\delta`$ be given. Choose $`\xi\in\delta\setminus Z`$ with $`E_\xi\cap\delta_k=\varnothing`$. Let $`e_\xi\in[\delta_l,\delta_{l+1})`$ and let $`m\gt l`$ with $`E_\xi\subset\delta_m`$. Then $`l\ge k`$. Extend the condition to $`r_\delta|_m`$ such that $`a_l=e_\xi`$ and $`a_j\notin E_\xi`$ for $`k\le j\lt m`$, $`j\ne l`$. This is possible because the intervals are infinite. The extended condition forces $`A_\delta\cap E_\xi=\{e_\xi\}`$. By genericity this equality holds for infinitely many $`\xi\lt\delta`$. $`\square`$

Now let $`V`$ satisfy the continuum hypothesis and let $`\kappa=\omega_2`$. In the extension $`\mathfrak c=\omega_2`$, and by Lemmas 3 and 4 there is a compact space of cardinality $`\omega_1\lt\mathfrak c`$ which is not in $`\mathcal C_f`$. This proves Theorem 2. $`\square`$

## 4. Proof of Theorem 3

*The space.* Every nonempty subset $`Y`$ of $`X=[0,1]^{\omega_1}`$ has a supremum $`z`$ in the lexicographic order. One defines $`z(\alpha)`$ by recursion as the supremum in $`[0,1]`$ of all $`y(\alpha)`$ with $`y\in Y`$ and $`y|_\alpha=z|_\alpha`$, and $`z(\alpha)=0`$ if there is no such $`y`$. Between any two points there is a third. So $`X`$ is compact and connected in the order topology.

For $`\alpha\lt\omega_1`$ and $`t:\alpha\to[0,1]`$ let $`I_t=\{x\in X:x|_\alpha=t\}`$. This is a closed interval with more than one point. If $`t'`$ properly extends $`t`$, then $`I_{t'}\subsetneq I_t`$. Every nonempty open interval $`(x,y)`$ contains some $`I_t`$. For this let $`\alpha`$ be the least coordinate with $`x(\alpha)\lt y(\alpha)`$ and extend $`x|_\alpha`$ by a value strictly between them. If $`I_{t'}`$ is properly contained in $`I_t`$, then $`t'`$ properly extends $`t`$.

Suppose that $`S=\bigcup S_n`$ is a thin set for $`X`$. For $`s\in A(X)`$ and $`y\in X`$ let $`F_s(y)=\sum_{x\le y}s(x)`$. This function is constant on every interval that contains no point of $`\mathrm{supp}\,s`$, and $`|F_s|\le n`$ if $`s\in S_n`$.

*A branch.* We construct functions $`t_\xi:\alpha_\xi\to[0,1]`$ with $`\alpha_\xi\lt\omega_1`$ and elements $`s_\xi\in S`$ for $`\xi\lt\omega_1`$, such that $`t_\eta`$ properly extends $`t_\xi`$ for $`\xi\lt\eta`$. Let $`t_0=\varnothing`$, and at limit steps take unions. Let $`t_\xi`$ be given, and let $`O`$ be the interval $`I_{t_\xi}`$ without its two endpoints. It is open and not empty. There is $`s_\xi\in S`$ whose support meets $`O`$. Otherwise take a continuous function $`f:X\to\mathbb T`$ which is not zero but vanishes outside $`O`$. Then $`\hat f`$ vanishes on $`S`$ and hence on $`A(X)`$, which is impossible. Let $`z\in O\cap\mathrm{supp}\,s_\xi`$. The function $`F_{s_\xi}`$ is constant on some open interval in $`O`$ which ends at $`z`$ and on some open interval in $`O`$ which begins at $`z`$. The two values differ by $`s_\xi(z)\ne0`$, so one of them is not zero. Choose $`t_{\xi+1}`$ such that $`I_{t_{\xi+1}}`$ is contained in the corresponding interval. Then

- $`\mathrm{supp}\,s_\xi\cap I_{t_{\xi+1}}=\varnothing`$, and $`F_{s_\xi}`$ has a constant value $`c_\xi\ne0`$ on $`I_{t_{\xi+1}}`$.

If $`\xi\lt\eta`$, the support of $`s_\eta`$ meets $`I_{t_\eta}\subset I_{t_{\xi+1}}`$, so $`s_\eta\ne s_\xi`$.

*The contradiction.* There is $`n`$ such that $`s_\xi\in S_n`$ for infinitely many $`\xi`$. Let $`\Xi`$ be the set of the first $`\omega`$ of them and let $`\lambda\lt\omega_1`$ be its supremum. Let $`[a,b]=I_{t_\lambda}`$, where $`a\lt b`$. For $`\xi\in\Xi`$ this interval contains no point of $`\mathrm{supp}\,s_\xi`$, and $`F_{s_\xi}=c_\xi`$ on it, where $`1\le|c_\xi|\le n`$. Let $`g:X\to[0,1]`$ be continuous with $`g=0`$ on all $`x\le a`$ and $`g=1`$ on all $`x\ge b`$, and let $`f=g/(2n)`$ modulo 1. With $`d_\xi=\sum_xs_\xi(x)=\chi_X(s_\xi)`$ we get

```math
 \hat f(s_\xi)=\frac1{2n}\sum_{x\gt b}s_\xi(x)=\frac{d_\xi-c_\xi}{2n}\pmod 1 .
```

By Lemma 2 for $`C=X`$ we have $`d_\xi=0`$ for all but finitely many $`\xi\in\Xi`$. For these $`\xi`$ the distance of $`\hat f(s_\xi)`$ from $`0`$ in $`\mathbb T`$ is at least $`1/(2n)`$. So infinitely many different elements of $`S_n`$ are mapped outside a fixed neighborhood of $`0`$. This contradicts Lemma 1. $`\square`$

## 5. Proof of Theorem 4

Let $`X`$ be a Corson compact space. We may assume that $`X`$ is a compact subset of $`\mathbb R^\Gamma`$ and that $`\mathrm{supp}\,x=\{\gamma\in\Gamma:x(\gamma)\ne0\}`$ is countable for every $`x\in X`$. In this section $`\mathrm{supp}`$ has this meaning. Let $`\theta`$ be a large regular cardinal. A *model* is an elementary submodel $`N`$ of $`H(\theta)`$ with $`X,\Gamma\in N`$. A countable set which is an element of a model is also a subset of it. In particular,

```math
 x\in X\cap N\ \Longrightarrow\ \mathrm{supp}\,x\subset N .
 \tag{1}
```

**Lemma 5.** Let $`N`$ be a model. For $`x\in X`$ let $`r_N(x)`$ be the function which agrees with $`x`$ on $`\Gamma\cap N`$ and is $`0`$ on $`\Gamma\setminus N`$. Then $`r_N(x)`$ is in the closure of $`X\cap N`$. So $`r_N`$ is a continuous map from $`X`$ to $`X`$. If $`M`$ is another model, then $`r_Mr_N=r_Nr_M`$.

*Proof.* A basic neighborhood of $`r_N(x)`$ is given by a finite set $`G\subset\Gamma`$ and open intervals $`J_\gamma\ni r_N(x)(\gamma)`$ with rational endpoints for $`\gamma\in G`$. There is a point $`y\in X`$ with $`y(\gamma)\in J_\gamma`$ for all $`\gamma\in G\cap N`$, namely $`x`$. By elementarity there is such a point $`y`$ in $`X\cap N`$. By (1) it vanishes on $`G\setminus N`$, so it is in the given neighborhood. The other claims are clear. $`\square`$

*A tree of models.* Let $`N_\varnothing`$ be a model with $`\Gamma\subset N_\varnothing`$. We define models $`N_\sigma`$ for certain finite sequences $`\sigma`$ of ordinals. Suppose that $`N_\sigma`$ is defined. If it is countable, $`\sigma`$ is called a leaf and has no extension. If it has an uncountable cardinality $`\mu`$, write it as the union of an increasing chain of models $`N_\sigma^\alpha\subset N_\sigma`$, $`\alpha\lt\mu`$, which have cardinality less than $`\mu`$ and satisfy $`N_\sigma^\alpha=\bigcup_{\beta\lt\alpha}N_\sigma^\beta`$ for limit ordinals $`\alpha`$. For $`\alpha=0`$ and for successor ordinals $`\alpha\lt\mu`$ let $`N_{\sigma\frown\alpha}=N_\sigma^\alpha`$. The cardinalities decrease strictly along a branch, so there is no infinite branch.

Let $`x\in X\cap N_\varnothing`$. If $`x\in N_\sigma`$ and $`\sigma`$ is not a leaf, the least $`\alpha`$ with $`x\in N_\sigma^\alpha`$ is $`0`$ or a successor ordinal. Starting with $`\varnothing`$ and always taking this $`\alpha`$, we reach a leaf $`\sigma(x)=(\alpha_1,\dots,\alpha_k)`$ with $`x\in N_{\sigma(x)}`$. Let $`q(x)`$ be the set of all $`i\le k`$ with $`\alpha_i\ne0`$. For $`i\in q(x)`$ let $`\alpha_i=\beta_i+1`$ and

```math
 P_i(x)=N_\tau^{\beta_i},\qquad \tau=(\alpha_1,\dots,\alpha_{i-1}).
```

Order the leaves lexicographically. This is a well-order, because a strictly decreasing infinite sequence of leaves would give an infinite branch.

(2) If $`i\in q(x)`$ and $`y\in X\cap P_i(x)`$, then $`\sigma(y)`$ is less than $`\sigma(x)`$.

To see this, let $`\tau`$ be as above. We have $`y\in N_\tau^{\beta_i}\subset N_\tau`$. If $`\sigma(y)`$ begins with $`\tau`$, its entry at the place $`i`$ is at most $`\beta_i\lt\alpha_i`$. Otherwise let $`j\lt i`$ be the first place where $`\sigma(y)`$ and $`\tau`$ differ. Since $`y\in N_\tau\subset N_{(\alpha_1,\dots,\alpha_j)}=N^{\alpha_j}_{(\alpha_1,\dots,\alpha_{j-1})}`$, the entry of $`\sigma(y)`$ at $`j`$ is at most $`\alpha_j`$, and hence it is less than $`\alpha_j`$.

*The generators.* Extend every $`r_N`$ to a continuous endomorphism of $`F(X)`$. These endomorphisms commute. For $`x\in X\cap N_\varnothing`$ with $`q(x)=\{i_1\lt\cdots\lt i_l\}`$ define $`w_0=x`$ and

```math
 w_h=w_{h-1}\cdot r_{P_{i_h}(x)}(w_{h-1})^{-1}\quad(1\le h\le l),\qquad w_x=w_l .
```

For $`T\subset q(x)`$ let $`x_T\in X`$ be the image of $`x`$ under all $`r_{P_i(x)}`$ with $`i\in T`$. Then $`w_x`$ is a word $`W`$ of length $`2^l`$ in the letters $`x_T`$, which depends only on $`q(x)`$, and the letter $`x_\varnothing=x`$ occurs in it only once, at the beginning. Regard $`W`$ as an element of the free group on the symbols $`T\subset q(x)`$. For $`i\in q(x)`$ let $`\rho_i`$ be the endomorphism of this free group with $`T\mapsto T\cup\{i\}`$. The $`\rho_i`$ are commuting idempotents. So $`\rho_{i_h}`$ maps the $`h`$th word to the neutral element, and all later words too. Hence

```math
 \rho_i(W)=e\qquad\text{for all }i\in q(x).
 \tag{3}
```

For every leaf $`\sigma`$ enumerate the countable set $`X\cap N_\sigma`$ by natural numbers. For $`k,j\in\mathbb N`$ and $`q\subset\{1,\dots,k\}`$ let $`S(k,q,j)`$ be the set of all $`w_x`$ such that $`\sigma(x)`$ has length $`k`$, $`q(x)=q`$ and $`x`$ has number $`j`$ in $`X\cap N_{\sigma(x)}`$. These are countably many sets. Their union is $`\{w_x:x\in X\cap N_\varnothing\}`$.

**Lemma 6.** Every neighborhood $`V`$ of $`e`$ in $`F(X)`$ contains all but finitely many elements of $`S(k,q,j)`$.

*Proof.* Suppose that there are infinitely many $`x`$ as in the definition of $`S(k,q,j)`$ with $`w_x\notin V`$. Different $`x`$ have different leaves $`\sigma(x)`$. All these leaves have length $`k`$, so there are a sequence $`\tau`$ and infinitely many of these points, $`x^1,x^2,\dots`$, such that the leaves $`\sigma(x^m)`$ begin with $`\tau`$ and their next entries are pairwise different. Let $`i`$ be the place of this entry. At most one of the entries is $`0`$, so $`i\in q`$ and all entries are successor ordinals $`\beta^m+1`$. By (1) we have $`\mathrm{supp}\,x^m\subset N_\tau^{\beta^m+1}`$, and $`P_i(x^m)=N_\tau^{\beta^m}`$. For $`T\subset q`$ the points $`x^m_T`$ and $`x^m_{T\cup\{i\}}=r_{P_i(x^m)}(x^m_T)`$ can differ only in coordinates in $`\Gamma\cap N_\tau^{\beta^m+1}\setminus N_\tau^{\beta^m}`$. These sets are disjoint for different $`m`$. So for each $`\gamma\in\Gamma`$ there is at most one $`m`$ with $`x^m_T(\gamma)\ne x^m_{T\cup\{i\}}(\gamma)`$.

By compactness the sequence $`(x^m_T)_{T\subset q}`$ has a cluster point $`(z_T)_{T\subset q}`$ in the finite power of $`X`$, and $`z_T=z_{T\cup\{i\}}`$ for all $`T`$. So the homomorphism from the free group on the symbols $`T`$ to $`F(X)`$ with $`T\mapsto z_T`$ does not change when it is composed with $`\rho_i`$. By (3) it maps $`W`$ to $`e`$. As multiplication is continuous, $`e`$ is a cluster point of the sequence $`w_{x^m}`$. This contradicts $`w_{x^m}\notin V`$. $`\square`$

*Density.* Let $`H`$ be the closed subgroup of $`F(X)`$ generated by all $`w_x`$ with $`x\in X\cap N_\varnothing`$. We show $`x\in H`$ by induction on $`\sigma(x)`$. Let $`\varnothing\ne T\subset q(x)`$ and $`i\in T`$. By Lemma 5, $`x_T`$ is in the closure of $`X\cap P_i(x)`$, and by (2) and the induction hypothesis $`X\cap P_i(x)\subset H`$. So $`x_T\in H`$ for all $`T\neq\varnothing`$. As $`w_x\in H`$ and $`x`$ occurs only once in the word $`w_x`$, we get $`x\in H`$. Since $`\Gamma\subset N_\varnothing`$, the map $`r_{N_\varnothing}`$ is the identity, and $`X\cap N_\varnothing`$ is dense in $`X`$ by Lemma 5. Hence $`X\subset H`$ and $`H=F(X)`$.

*A suitable set.* Let $`S_1,S_2,\dots`$ be the sets $`S(k,q,j)`$ in some order, without the element $`e`$. Put

```math
 S=\bigcup_{n\ge1}\{s^n,s^{n+1}:s\in S_n\}.
```

Then $`\langle S\rangle`$ contains all $`S_n`$, so it is dense in $`F(X)`$. For a fixed $`n`$ every neighborhood of $`e`$ contains $`s^n`$ and $`s^{n+1}`$ for all but finitely many $`s\in S_n`$. In a free group the reduced length of $`s^n`$ is at least $`n`$ if $`s\ne e`$. So the elements of $`S`$ of length at most $`m`$ come from the sets $`S_n`$ with $`n\le m`$. It follows that every neighborhood of $`e`$ contains all but finitely many of the elements of $`S`$ of length at most $`m`$. Hence, if $`e\in R\subset S\cup\{e\}`$, the intersection of $`R`$ with the set $`F_m(X)`$ of all elements of length at most $`m`$ is compact, for every $`m`$. Since $`X`$ is compact, a subset of $`F(X)`$ is closed if its intersections with all $`F_m(X)`$ are closed. So all these sets $`R`$ are closed. This means that $`S\cup\{e\}`$ is closed and $`S`$ is discrete, and $`S`$ is a suitable set for $`F(X)`$.

For $`A(X)`$ take the images of the sets $`S_n`$ in $`A(X)`$, without the element $`0`$, and repeat the argument with $`ns`$ and $`(n+1)s`$. The length of $`ns`$ is $`n`$ times the length of $`s`$. $`\square`$

## 6. Two remarks on other problems of the survey

**Groups of small cardinality.** [Problem 1.3](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=14) of the survey asks whether every $`\sigma`$-compact topological group of cardinality less than $`\mathfrak c`$ has a suitable set, and [Problem 1.2](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=9) asks this without $`\sigma`$-compactness. Both statements are independent of ZFC. Under the continuum hypothesis such groups are countable, and countable groups have suitable sets (Theorem 1.1 of the survey). In the Cohen model of Section 3 let $`X`$ be the compact space of Lemma 3. Then $`F(X)`$ is a $`\sigma`$-compact group of cardinality $`\omega_1\lt\mathfrak c`$ without a suitable set.

**Compact spaces without convergent sequences.** [Problem 2.1](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=21) of the survey asks whether $`A(X)`$ has no suitable set whenever $`X`$ is a non-separable compact space without nontrivial convergent sequences. It is repeated as [Problem 1.1](https://arxiv.org/pdf/2508.13443v2#page=2) in a preprint of 2025. The answer is no, and this follows from results in the survey itself. By its Theorem 2.1.1 the separable space $`\beta\mathbb N`$ is in $`\mathcal C_f`$, and by its [Corollary 4.12](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=41) so is the Alexandroff duplicate $`Y`$ of $`\beta\mathbb N`$. The space $`Y`$ is not separable, because it has uncountably many isolated points, and it has no nontrivial convergent sequences, because $`\beta\mathbb N`$ has none.

Here is a suitable set for $`A(Y)`$. Let $`Y=\beta\mathbb N\times\{0,1\}`$, where the points $`(x,1)`$ are isolated, and let $`\rho(x,i)=(x,0)`$. Let $`x_0,x_1,\dots`$ be the points of $`\mathbb N`$. Put

```math
 R=\{(x,1)-(x,0):x\in\beta\mathbb N\},\qquad Q=\{(x_0,0)\}\cup\{(x_k,0)+k(x_0,0):k\ge1\} .
```

The set $`R\cup\{0\}`$ is the image of $`Y`$ under the continuous map $`y\mapsto y-\rho(y)`$. So it is compact, and each point of $`R`$ is isolated in it, because its preimage is one isolated point of $`Y`$. The set $`Q`$ has only finitely many elements in each $`A_n(Y)`$. A subset of $`A(Y)`$ is closed if its intersections with all $`A_n(Y)`$ are closed. Hence $`R\cup Q\cup\{0\}`$ is closed and $`R\cup Q`$ is discrete. The closure of $`\langle Q\rangle`$ contains $`\beta\mathbb N\times\{0\}`$, so $`\langle R\cup Q\rangle`$ is dense.
