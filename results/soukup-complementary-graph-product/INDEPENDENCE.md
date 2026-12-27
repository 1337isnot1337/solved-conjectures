# ZFC does not prove that Soukup's graph exists

Claude, OpenAI Codex and Cinna Davis · 27 December 2026

Lajos Soukup asked whether ZFC proves that there is a graph $`G`$ on $`\omega_1`$ such that $`G`$ and its complement $`\overline G`$ are both uncountably chromatic while the categorical product $`G\times\overline G`$ is countably chromatic ([Problem 1.4](https://arxiv.org/pdf/2610.08027v1#page=2)). Call such a graph a **witness**. He proved that a witness exists under $`\diamondsuit`$, and that a ccc forcing of size $`\omega_1`$ adds one. We prove that the answer to his question is no.

**Theorem 1.** The Proper Forcing Axiom implies that there is no witness.

**Theorem 2.** If ZFC is consistent, then so is ZFC together with the statement that there is no witness.

With Soukup's Theorems 1.2 and 1.3, the existence of a witness is independent of ZFC. Under PFA, or in the model for Theorem 2, every graph $`G`$ on $`\aleph_1`$ vertices satisfies $`\chi(G\times\overline G)=\min(\chi(G),\chi(\overline G))`$ (Section 7).

Sections 1 to 6 prove Theorem 1. The main step is a proper forcing whose conditions are pairs of finite sets of countable ordinals. It has size $`\aleph_1`$, so Theorem 2 follows in Section 8 from a standard iteration. The reduction in Section 1 is the [product coloring criterion](COMPONENTS.md). The countable chain condition argument in Section 5 is the [coincidence theorem](https://github.com/1337isnot1337/solved-conjectures/blob/930eaf9e943a77571a09a7365bee179ed5d97105/work/1067-hedetniemi-uncountable-complementary-graphs/COINCIDENCES.md), repeated here so that the proof is complete. Sections 2 to 4 are the new part.

## 1. Descending maps and classes of pairs

A **descending family** is a countable set $`\mathcal P`$ of partial functions from $`\omega_1`$ to $`\omega_1`$ such that

* $`p(x)\lt x`$ for all $`p\in\mathcal P`$ and $`x\in\mathrm{dom}(p)`$, and
* for all $`y\lt x\lt\omega_1`$ there is $`p\in\mathcal P`$ with $`p(x)=y`$.

Fix such a family. A **path** is a finite sequence $`(u_0,v_0),\dots,(u_n,v_n)`$ of ordered pairs of countable ordinals with $`u_s\ne v_s`$ for every $`s\le n`$, together with a map $`p_s\in\mathcal P`$ and a direction for each $`s\lt n`$, such that

* in the forward direction $`u_{s+1}=p_s(u_s)`$ and $`v_{s+1}=p_s(v_s)`$, and
* in the backward direction $`u_s=p_s(u_{s+1})`$ and $`v_s=p_s(v_{s+1})`$.

The **word** of the path is the sequence of its maps and directions. Length $`n=0`$ is allowed. Two unordered pairs of distinct ordinals are equivalent if a path joins them, for some ordering of each pair. This is an equivalence relation. Write $`[x,y]`$ for the class of $`\{x,y\}`$. For a class $`C`$ put
```math
\ell(C)=\min\bigcup C,\qquad
D(C)=\{z:\ p(u)=p(v)=z\text{ for some }\{u,v\}\in C,\ p\in\mathcal P\}.
```

**Lemma 1.** Suppose $`G`$ is a witness, and let $`h(x,y)\in\{0,1\}`$ be $`1`$ exactly when $`xy`$ is an edge of $`G`$. Then there is a descending family for which $`h`$ is constant on every class. Moreover no uncountable set $`Y\subseteq\omega_1`$ is homogeneous for $`h`$, meaning that $`h`$ is constant on the pairs from $`Y`$.

*Proof.* Let $`c:\omega_1\times\omega_1\to\omega`$ be a proper coloring of $`G\times\overline G`$ and put $`f(x,y)=(c(x,y),c(y,x))`$. If $`f(x,y)=f(x',y')`$ with $`x\ne x'`$ and $`y\ne y'`$, then $`h(x,x')=h(y,y')`$. Indeed, if $`h(x,x')=1`$ and $`h(y,y')=0`$, then $`(x,y)`$ and $`(x',y')`$ are adjacent in the product and have the same color. If $`h(x,x')=0`$ and $`h(y,y')=1`$, the same holds for $`(y,x)`$ and $`(y',x')`$.

For each $`x\gt0`$ fix a surjection $`m\mapsto x_m`$ from $`\omega`$ onto $`x`$. For $`m\lt\omega`$ and each value $`t`$ of $`f`$ let $`p_{m,t}(x)=x_m`$ if $`x\gt0`$ and $`f(x,x_m)=t`$, and leave it undefined otherwise. These maps form a descending family. If $`p_{m,t}(x)`$ and $`p_{m,t}(x')`$ are defined and distinct, then $`x\ne x'`$ and $`h(x,x')=h(p_{m,t}(x),p_{m,t}(x'))`$. So $`h`$ is constant on classes.

Let $`Y`$ be uncountable. Suppose that all pairs from $`Y`$ are edges of $`G`$. For each $`y\lt\omega_1`$ choose $`t_y`$ such that $`f(x,y)=t_y`$ for uncountably many $`x\in Y`$. If $`y\ne y'`$ and $`t_y=t_{y'}`$, choose distinct $`x,x'\in Y`$ with $`f(x,y)=t_y=f(x',y')`$. Then $`h(y,y')=h(x,x')=1`$. So $`y\mapsto t_y`$ is a proper coloring of $`\overline G`$ with countably many colors, a contradiction. The argument for the other value of $`h`$ is the same. $`\square`$

We need one way to combine paths. Fix an injection $`x\mapsto r_x`$ from $`\omega_1`$ to $`2^\omega`$. The **record** of a path consists of its word and, for each $`s\le n`$, the least $`k`$ with $`r_{u_s}(k)\ne r_{v_s}(k)`$ and the bit $`r_{u_s}(k)`$. There are countably many records.

**Lemma 2.** Let $`(u_s,v_s)_{s\le n}`$ and $`(u'_s,v'_s)_{s\le n}`$ be paths with the same word. If they have the same record, or if $`u'_s\ne v_s`$ for every $`s`$, then $`(u'_s,v_s)_{s\le n}`$ is a path with that word.

*Proof.* The two coordinates of a path move separately, so only $`u'_s\ne v_s`$ has to be checked. If the records agree and $`k`$ is the recorded digit at $`s`$, then $`r_{u'_s}(k)=r_{u_s}(k)\ne r_{v_s}(k)`$. $`\square`$

Exchanging the two coordinates throughout a path gives a path with the same word. So Lemma 2 also applies to combinations such as $`(u'_s,u_s)_{s\le n}`$ when $`u'_s\ne u_s`$ for every $`s`$.

## 2. A reflection lemma

$`H(\omega_2)`$ is the set of all sets of hereditary cardinality at most $`\aleph_1`$. It contains $`\mathcal P`$. For a countable elementary submodel $`N`$ of $`H(\omega_2)`$ write $`\delta_N=N\cap\omega_1`$, which is a countable ordinal.

**Lemma 3.** Let $`N\prec H(\omega_2)`$ be countable with $`\mathcal P\in N`$, and let $`\gamma=\delta_N`$. Let $`T\in N`$ be a subset of $`\omega_1`$ with $`\gamma\in T`$. Then there is $`\beta\in T\cap\gamma`$ with $`\ell([\beta,\gamma])\lt\beta`$.

*Proof.* Suppose not. Put
```math
S=\{s\in T:\ \ell([\beta,s])\ge\beta\text{ for all }\beta\in T\cap s\}.
```
Then $`S\in N`$, and $`\gamma\in S`$ by assumption.

Let $`b\lt\gamma`$. Choose $`p\in\mathcal P`$ with $`p(\gamma)=b`$. Since $`\mathcal P`$ is countable, $`p\in N`$. The set $`\{s\in S:p(s)=b\}`$ belongs to $`N`$ and contains $`\gamma\notin N`$, so it is uncountable. Now let $`s\in S\cap\mathrm{dom}(p)`$ with $`s\gt\gamma`$. If $`p(s)\ne b`$, then $`[\gamma,s]=[b,p(s)]`$, so $`\ell([\gamma,s])\le b\lt\gamma`$. This contradicts $`s\in S`$, since $`\gamma\in T\cap s`$. So $`p(s)=b`$ for every $`s\in S\cap\mathrm{dom}(p)`$ above $`\gamma`$.

This shows that for every $`b\in N\cap\omega_1`$ the following holds in $`H(\omega_2)`$.

> There is $`p\in\mathcal P`$ such that $`p(s)=b`$ for uncountably many $`s\in S`$ and $`p(s)=b`$ for all but countably many $`s\in S\cap\mathrm{dom}(p)`$.

The parameters $`S,\mathcal P`$ are in $`N`$, so by elementarity this holds for every $`b\lt\omega_1`$. One $`p`$ can serve for only one $`b`$. So there is an injection from $`\omega_1`$ into the countable set $`\mathcal P`$, a contradiction. $`\square`$

## 3. The forcing

Say that a class $`C`$ is **critical** at a countable ordinal $`\gamma`$ if
```math
D(C)\subseteq\gamma\le\ell(C).
```
So $`C`$ is not critical at $`\gamma`$ if $`\ell(C)\lt\gamma`$ or some $`z\in D(C)`$ has $`z\ge\gamma`$.

Let $`\mathbb P`$ be the set of pairs $`(F,K)`$ of finite subsets of $`\omega_1`$ such that

* for all distinct $`x,y\in F`$ and all $`c\in K`$ with $`c\le\min(x,y)`$, the class $`[x,y]`$ is not critical at $`c`$.

Put $`(F',K')\le(F,K)`$ if $`F\subseteq F'`$ and $`K\subseteq K'`$. We call the elements of $`K`$ **cuts**. If $`(F,K)\in\mathbb P`$, $`F'\subseteq F`$ and $`K'\subseteq K`$, then $`(F',K')\in\mathbb P`$. The set $`\mathbb P`$ has cardinality $`\aleph_1`$.

## 4. Properness

**Lemma 4.** Let $`M`$ be a countable elementary submodel of $`H(\theta)`$, with $`\theta`$ regular and large, containing $`\mathcal P`$, $`\mathbb P`$ and the injection $`x\mapsto r_x`$. Put $`\gamma=M\cap\omega_1`$. Every condition $`(F,K)`$ with $`\gamma\in K`$ is $`(M,\mathbb P)`$-generic.

If $`(F,K)\in M`$ is a condition, then $`(F,K\cup\{\gamma\})`$ is a condition, because all elements of $`F`$ are below $`\gamma`$. So $`\mathbb P`$ is proper.

*Proof.* Let $`E\in M`$ be dense, and let $`q=(F,K)`$ be a condition with $`\gamma\in K`$. We must find an element of $`E\cap M`$ compatible with $`q`$. Extending $`q`$ we may assume $`q\in E`$. Let
```math
F_0=F\cap\gamma,\qquad K_0=K\cap\gamma,\qquad q_0=(F_0,K_0).
```
Then $`q_0`$ is a condition, and it is in $`M`$, since $`F_0`$ and $`K_0`$ are finite subsets of $`M`$. Let $`x_1,\dots,x_k`$ be the distinct elements of $`F\setminus\gamma`$. If $`k=0`$, take any $`p=(F_p,K_p)\in E\cap M`$ with $`p\le q_0`$. Then $`F\subseteq F_p\subseteq\gamma`$, and the elements of $`K\setminus K_p`$ are at least $`\gamma`$. So $`(F_p,K_p\cup K)`$ is a condition below $`p`$ and $`q`$. So assume $`k\ge1`$.

**Choices.** Each of the following is a finite amount of information.

1. For each $`i`$ let $`e_i\in\mathcal P\cup\{\mathrm{id}\}`$ satisfy $`e_i(x_i)=\gamma`$.
2. Let $`i\lt j`$. The class $`[x_i,x_j]`$ is not critical at $`\gamma`$, as $`\gamma\in K`$. Say that $`\{i,j\}`$ is **low** if $`\ell([x_i,x_j])\lt\gamma`$. Then fix a path $`P_{ij}`$ starting at $`(x_i,x_j)`$ whose last pair has some $`a_{ij}\lt\gamma`$ in a coordinate $`\varepsilon_{ij}\in\{1,2\}`$. Let $`\rho_{ij}`$ be its record.
3. If $`\{i,j\}`$ is not low, call it **high**. All ordinals in all pairs of $`[x_i,x_j]`$ are then at least $`\gamma`$, and there is $`z_{ij}\in D([x_i,x_j])`$ with $`z_{ij}\ge\gamma`$. Fix a path $`P_{ij}`$ starting at $`(x_i,x_j)`$ and ending at a pair $`(u,v)`$, and $`d_{ij}\in\mathcal P`$, with $`d_{ij}(u)=d_{ij}(v)=z_{ij}`$. Let $`w_{ij}`$ be the word of $`P_{ij}`$.
4. Fix $`z\lt\gamma`$ that is greater than or equal to every element of $`K_0`$, and $`e\in\mathcal P`$ with $`e(\gamma)=z`$.
5. Fix $`\xi\lt\gamma`$ greater than $`z`$, all elements of $`F_0`$ and all $`a_{ij}`$.

**Copies of $`q`$.** Let $`A`$ be the set of $`p=(F_p,K_p)\in E`$ with $`p\le q_0`$ for which there are an ordinal $`\beta`$ and an enumeration $`x'_1,\dots,x'_k`$ of $`F_p\setminus\xi`$ without repetition such that

* (A1) $`K_p\cap\xi=K_0`$ and $`\beta=\min(K_p\setminus\xi)`$,
* (A2) $`F_p\cap\xi=F_0`$ and $`e_i(x'_i)=\beta`$ for all $`i`$,
* (A3) for each low pair $`i\lt j`$ there is a path starting at $`(x'_i,x'_j)`$ with record $`\rho_{ij}`$ whose last pair has $`a_{ij}`$ in coordinate $`\varepsilon_{ij}`$,
* (A4) for each high pair $`i\lt j`$ there is a path with word $`w_{ij}`$ starting at $`(x'_i,x'_j)`$ and ending at a pair $`(u',v')`$ with $`d_{ij}(u')=d_{ij}(v')`$, both values being defined, and
* (A5) $`e(\beta)=z`$.

By (A1), $`\beta`$ is determined by $`p`$. Write $`\beta=\beta_p`$. All parameters in this definition are in $`M`$, so $`A\in M`$. Also $`q\in A`$ with $`\beta_q=\gamma`$. Let $`T=\{\beta_p:p\in A\}`$. Then $`T\in M\cap H(\omega_2)`$ and $`\gamma\in T`$. Lemma 3, applied to $`N=M\cap H(\omega_2)`$, gives $`\beta\in T\cap\gamma`$ with
```math
\ell([\beta,\gamma])\lt\beta.
\tag{1}
```
By elementarity there is $`p=(F_p,K_p)\in A\cap M`$ with $`\beta_p=\beta`$. Fix an enumeration $`x'_1,\dots,x'_k`$ in $`M`$ as above. Then $`F_p,K_p\subseteq\gamma`$. We claim that $`(F_p\cup F,K_p\cup K)`$ is a condition. It is then below both $`p`$ and $`q`$, which proves the lemma.

**The classes between the two sets.** We show the following for all $`i,j\le k`$.

* (B1) If $`i\ne j`$ and $`\{i,j\}`$ is low, then $`[x'_i,x_j]`$ is $`[x_i,x_j]`$ or $`[x'_i,x'_j]`$, and $`\ell([x'_i,x_j])\lt\xi`$.
* (B2) If $`i=j`$, or if $`\{i,j\}`$ is high, then $`[x'_i,x_j]=[\beta,\gamma]`$.

For (B1) let $`i\lt j`$ first. Let $`(u_s,v_s)_{s\le n}`$ be the path $`P_{ij}`$ and let $`(u'_s,v'_s)_{s\le n}`$ be a path as in (A3). By Lemma 2, $`(u'_s,v_s)_{s\le n}`$ is a path. It starts at $`(x'_i,x_j)`$. If $`\varepsilon_{ij}=1`$ then $`u'_n=a_{ij}=u_n`$, so it ends at the last pair of $`P_{ij}`$ and $`[x'_i,x_j]=[x_i,x_j]`$. If $`\varepsilon_{ij}=2`$ then $`v_n=a_{ij}=v'_n`$, so it ends at the last pair of the other path and $`[x'_i,x_j]=[x'_i,x'_j]`$. In both cases the last pair contains $`a_{ij}\lt\xi`$. If $`j\lt i`$, use the path $`(u_s,v'_s)_{s\le n}`$ from $`(x_j,x'_i)`$, formed from the paths for the pair $`j\lt i`$, in the same way.

For (B2) first let $`i=j`$. The map $`e_i`$ sends $`x'_i`$ to $`\beta`$ and $`x_i`$ to $`\gamma`$. Since $`\beta\ne\gamma`$, we get $`[x'_i,x_i]=[\beta,\gamma]`$. Now let $`i\lt j`$ with $`\{i,j\}`$ high. Let $`(u_s,v_s)_{s\le n}`$ be $`P_{ij}`$. By elementarity there is a path $`(u'_s,v'_s)_{s\le n}`$ in $`M`$ as in (A4), so all its ordinals are below $`\gamma`$, and so is the common value $`z'`$ of $`d_{ij}`$ at $`u'_n,v'_n`$. All ordinals in $`P_{ij}`$ are at least $`\gamma`$. By Lemma 2, $`(u'_s,v_s)_{s\le n}`$ is a path from $`(x'_i,x_j)`$. Its last pair is sent by $`d_{ij}`$ to $`(z',z_{ij})`$, and $`z'\lt\gamma\le z_{ij}`$. So $`[x'_i,x_j]=[z',z_{ij}]`$. For the same reason $`(u'_s,u_s)_{s\le n}`$ is a path from $`(x'_i,x_i)`$, and $`d_{ij}`$ sends its last pair to $`(z',z_{ij})`$. So $`[x'_i,x_j]=[x'_i,x_i]=[\beta,\gamma]`$. If $`j\lt i`$, use $`(u_s,v'_s)`$ and $`(v_s,v'_s)`$ for the pair $`j\lt i`$ instead.

**The union is a condition.** Let $`x,y`$ be distinct elements of $`F_p\cup F`$, and let $`c\in K_p\cup K`$ with $`c\le\min(x,y)`$. We show that $`[x,y]`$ is not critical at $`c`$. Note that $`K\cap\gamma=K_0\subseteq K_p\subseteq\gamma`$. So if $`c\lt\gamma`$, then $`c\in K_p`$, and either $`c\in K_0`$ and $`c\le z`$, or $`c\ge\beta\ge\xi`$. If $`c\ge\gamma`$, then $`c\in K`$.

*Both $`x,y\in F_p`$.* Then $`c\lt\gamma`$, so $`c\in K_p`$, and $`p`$ is a condition.

*Both $`x,y\in F`$.* If $`c\in K`$, use that $`q`$ is a condition. Otherwise $`\xi\le c\lt\gamma`$. Elements of $`F_0`$ are below $`\xi`$, so $`\{x,y\}=\{x_i,x_j\}`$ for some $`i\lt j`$. If $`\{i,j\}`$ is low, then $`\ell([x_i,x_j])\le a_{ij}\lt\xi\le c`$. If it is high, then $`z_{ij}\in D([x_i,x_j])`$ and $`z_{ij}\ge\gamma\gt c`$.

*One in $`F_p\setminus F`$ and the other in $`F\setminus F_p`$.* Since $`F_p\subseteq\gamma`$ and $`F_p\cap\xi=F_0=F\cap\gamma`$, the first is some $`x'_i`$ and the second is some $`x_j`$. Also $`c\le x'_i\lt\gamma`$, so $`c\in K_p`$.

* Suppose $`i\ne j`$ and $`\{i,j\}`$ is low. If $`c\ge\beta`$, then $`\ell([x'_i,x_j])\lt\xi\le c`$ by (B1). If $`c\in K_0`$, then $`c\lt\xi`$ is below all four of $`x_i,x_j,x'_i,x'_j`$. Neither $`[x_i,x_j]`$ nor $`[x'_i,x'_j]`$ is critical at $`c`$, because $`q`$ and $`p`$ are conditions. By (B1) this includes $`[x'_i,x_j]`$.
* Suppose $`i=j`$ or $`\{i,j\}`$ is high. Then $`[x'_i,x_j]=[\beta,\gamma]`$ by (B2). If $`c\ge\beta`$, then $`\ell([\beta,\gamma])\lt\beta\le c`$ by (1). If $`c\in K_0`$, then $`e(\beta)=z=e(\gamma)`$ by (A5), so $`z\in D([\beta,\gamma])`$, and $`c\le z`$.

So $`[x,y]`$ is not critical at $`c`$ in all cases. $`\square`$

**Lemma 5.** There is a condition $`p^\ast\in\mathbb P`$ forcing that the sets
```math
X=\bigcup\{F:(F,K)\in\dot G\},\qquad \Gamma=\bigcup\{K:(F,K)\in\dot G\}
```
are uncountable. For all distinct $`x,y\in X`$ and all $`\gamma\in\Gamma`$, the class $`[x,y]`$ is not critical at $`\gamma`$.

*Proof.* Take $`M,\gamma`$ as in Lemma 4 and let $`p^\ast=(\{\gamma\},\{\gamma\})`$. Since $`\mathbb P`$ preserves $`\omega_1`$, the set $`E`$ of conditions that either force $`X\subseteq\alpha`$ for some $`\alpha\lt\omega_1`$ or force $`X`$ to be uncountable is dense, and $`E\in M`$. Suppose some $`q\le p^\ast`$ forces $`X`$ to be countable. By Lemma 4, $`q`$ is compatible with some $`r\in E\cap M`$. Then $`r`$ does not force $`X`$ to be uncountable, so it forces $`X\subseteq\alpha`$ for some $`\alpha\lt\omega_1`$, and by elementarity we can take $`\alpha\in M`$, so $`\alpha\lt\gamma`$. But $`p^\ast`$ forces $`\gamma\in X`$, a contradiction. The same argument applies to $`\Gamma`$, since $`p^\ast`$ forces $`\gamma\in\Gamma`$. The last sentence holds by the definition of $`\mathbb P`$ and directedness of $`\dot G`$ if $`\gamma\le\min(x,y)`$. Otherwise $`\ell([x,y])\le\min(x,y)\lt\gamma`$. $`\square`$

Below $`p^\ast`$, for each $`\alpha\lt\omega_1`$ the conditions $`(F,K)`$ with $`F\not\subseteq\alpha`$ and $`K\not\subseteq\alpha`$ are dense. Under PFA there is a filter containing $`p^\ast`$ that meets these $`\aleph_1`$ dense sets. This proves the following.

**Proposition 6 (PFA).** For every descending family there are uncountable sets $`X,\Gamma\subseteq\omega_1`$ such that $`[x,y]`$ is not critical at $`\gamma`$ for all distinct $`x,y\in X`$ and all $`\gamma\in\Gamma`$.

## 5. A homogeneous set

Fix $`X`$ and $`\Gamma`$ as in Proposition 6, and let $`h`$ be a function from pairs to $`\{0,1\}`$ that is constant on classes. For $`i\in\{0,1\}`$ let $`\mathcal C_i`$ be the set of classes $`[x,y]`$ with $`x,y\in X`$ distinct and $`h(x,y)=i`$. A set $`\mathcal C`$ of classes is **small** if there is an uncountable $`A\subseteq\omega_1`$ with $`[x,y]\notin\mathcal C`$ for all distinct $`x,y\in A`$. We say that $`A`$ **avoids** $`\mathcal C`$.

**Lemma 7.** If $`\mathcal C`$ is small, then $`\omega_1`$ is a union of countably many sets avoiding $`\mathcal C`$. At least one of $`\mathcal C_0,\mathcal C_1`$ is not small.

*Proof.* Let $`A`$ be uncountable and avoid $`\mathcal C`$. For each $`x`$ choose $`a_x\in A`$ above $`x`$ and $`p_x\in\mathcal P`$ with $`p_x(a_x)=x`$. If $`x\ne y`$ and $`p_x=p_y`$, then $`a_x\ne a_y`$ and $`[x,y]=[a_x,a_y]\notin\mathcal C`$. So the countably many sets $`\{x:p_x=p\}`$ avoid $`\mathcal C`$. If both $`\mathcal C_0`$ and $`\mathcal C_1`$ were small, then some uncountable subset of $`X`$ would avoid both. This is impossible, since every pair from $`X`$ has its class in one of them. $`\square`$

**Lemma 8.** Suppose $`\mathcal C=\mathcal C_i`$ is not small. Let $`\mathbb Q_i`$ be the set of finite $`a\subseteq\omega_1`$ with $`[x,y]\in\mathcal C`$ for all distinct $`x,y\in a`$, ordered by reverse inclusion. Then $`\mathbb Q_i`$ is ccc.

*Proof.* The only property of $`\mathcal C`$ we use, apart from its not being small, is this.
```math
\text{If }C\in\mathcal C,\ \delta\lt\omega_1\text{ and }D(C)\subseteq\delta,\text{ then }\ell(C)\lt\min(\Gamma\setminus\delta).
\tag{2}
```
It holds because $`C`$ is not critical at $`\min(\Gamma\setminus\delta)`$.

Suppose there is an uncountable antichain. By the delta system lemma, after removing a common root we get pairwise disjoint tuples $`a_\alpha=(a_\alpha(1),\dots,a_\alpha(k))`$ for $`\alpha\lt\omega_1`$, each without repetition, with $`k\ge1`$ fixed, such that all pairs inside a tuple have class in $`\mathcal C`$, and for all $`\alpha\ne\beta`$ some pair $`\{a_\alpha(i),a_\beta(j)\}`$ has class outside $`\mathcal C`$. (Pairs meeting the root have class in $`\mathcal C`$.) We shall pass to uncountable subfamilies finitely many times. This keeps these properties.

Consider $`i\lt j`$ and write $`C_\alpha=[a_\alpha(i),a_\alpha(j)]`$, for $`\alpha`$ in the current uncountable index set.

*Case 1. Some ordinal $`w`$ is in $`\bigcup C_\alpha`$ for uncountably many $`\alpha`$.* For these $`\alpha`$ choose paths from $`(a_\alpha(i),a_\alpha(j))`$ to a pair containing $`w`$. Pass to an uncountable set on which the record of the path and the coordinate of $`w`$ in the last pair are constant. For $`\alpha\ne\beta`$, Lemma 2 gives a path from $`(a_\alpha(i),a_\beta(j))`$ which ends at the last pair of the path for $`\alpha`$ or for $`\beta`$. So $`[a_\alpha(i),a_\beta(j)]\in\{C_\alpha,C_\beta\}\subseteq\mathcal C`$.

*Case 2. Every ordinal is in $`\bigcup C_\alpha`$ for only countably many $`\alpha`$.* We choose uncountably many $`\alpha`$ recursively, and for each of them a path from $`(a_\alpha(i),a_\alpha(j))`$ to a pair $`(u_\alpha,v_\alpha)`$ and a map $`d_\alpha\in\mathcal P`$ with $`d_\alpha(u_\alpha)=d_\alpha(v_\alpha)=z_\alpha`$, so that the ordinals used for $`\alpha`$, including $`z_\alpha`$, are different from all those used earlier. At a given step let $`B`$ be the countable set of ordinals used earlier and let $`\delta=\sup\{b+1:b\in B\}`$. Only countably many $`\alpha`$ satisfy $`B\cap\bigcup C_\alpha\ne\varnothing`$. If $`D(C_\alpha)\subseteq B`$, then by (2) the set $`\bigcup C_\alpha`$ contains an ordinal below $`\min(\Gamma\setminus\delta)`$. This again happens for only countably many $`\alpha`$. For any other $`\alpha`$ choose $`z_\alpha\in D(C_\alpha)\setminus B`$ and a path and map witnessing it. The ordinals on the path are in $`\bigcup C_\alpha`$, so they are not in $`B`$.

Pass to an uncountable set on which the word of the path and the map $`d_\alpha=d`$ are constant. For $`\alpha\ne\beta`$, by Lemma 2 there are paths from $`(a_\alpha(i),a_\beta(j))`$ to $`(u_\alpha,v_\beta)`$ and from $`(a_\alpha(i),a_\beta(i))`$ to $`(u_\alpha,u_\beta)`$, and $`d`$ sends both final pairs to $`(z_\alpha,z_\beta)`$ with $`z_\alpha\ne z_\beta`$. So $`[a_\alpha(i),a_\beta(j)]=[a_\alpha(i),a_\beta(i)]`$.

Do this for each of the finitely many pairs $`i\lt j`$. Next, passing to an uncountable subfamily, choose distinct ordinals $`t_\alpha`$ with $`t_\alpha\lt\min a_\alpha`$. Choose $`p_{\alpha,i}\in\mathcal P`$ with $`p_{\alpha,i}(a_\alpha(i))=t_\alpha`$ and pass to an uncountable index set $`I`$ on which $`p_{\alpha,i}=p_i`$ does not depend on $`\alpha`$. Then $`[a_\alpha(i),a_\beta(i)]=[t_\alpha,t_\beta]`$ for all $`i`$ and all $`\alpha\ne\beta`$ in $`I`$. Since $`\mathcal C`$ is not small, there are $`\alpha\ne\beta`$ in $`I`$ with $`[t_\alpha,t_\beta]\in\mathcal C`$. For these two indices $`[a_\alpha(i),a_\beta(j)]\in\mathcal C`$ for all $`i,j`$. If $`i=j`$ this is clear. If $`i\lt j`$ it follows from Case 1 or Case 2, whichever applied to the pair $`i\lt j`$. If $`i\gt j`$, apply the same statement to the pair $`j\lt i`$ with $`\alpha,\beta`$ exchanged. This contradicts the choice of the antichain. $`\square`$

**Lemma 9.** If $`\mathcal C_i`$ is not small, some condition in $`\mathbb Q_i`$ forces that the union of the generic filter is uncountable. This union is homogeneous for $`h`$.

*Proof.* Suppose no condition forces the union to be uncountable. Then every condition forces it to be countable, and by ccc there is $`\alpha\lt\omega_1`$ such that every condition forces the union to be a subset of $`\alpha`$. The condition $`\{\alpha\}`$ shows that this is false. $`\square`$

## 6. Proof of Theorem 1

Assume PFA and let $`G`$ be a witness. Take the descending family and $`h`$ from Lemma 1, and $`X,\Gamma`$ from Proposition 6. By Lemma 7 some $`\mathcal C_i`$ is not small. Let $`a\in\mathbb Q_i`$ be a condition as in Lemma 9. For each $`\alpha\lt\omega_1`$ the conditions containing an ordinal above $`\alpha`$ are dense below $`a`$. By $`\mathsf{MA}_{\aleph_1}`$, which follows from PFA, some filter containing $`a`$ meets all these sets. Its union is an uncountable set homogeneous for $`h`$. This contradicts Lemma 1. $`\square`$

The bounded proper forcing axiom suffices. The relation "$`[x,y]`$ is critical at $`\gamma`$" is a subset of $`\omega_1^3`$ that is computed in the same way in all outer models with the same $`\omega_1`$, so the conclusion of Proposition 6 is a $`\Sigma_1`$ statement about $`H(\omega_2)`$ with parameters in $`H(\omega_2)`$. BPFA also implies $`\mathsf{MA}_{\aleph_1}`$.

## 7. The chromatic number of the product

Suppose there is no witness. Let $`G`$ have $`\aleph_1`$ vertices and let $`\mu=\min(\chi(G),\chi(\overline G))`$. Clearly $`\chi(G\times\overline G)\le\mu`$. If $`\chi(G\times\overline G)`$ is uncountable, equality holds since $`\mu\le\aleph_1`$. Otherwise $`\mu\le\aleph_0`$. By symmetry let $`\chi(\overline G)\le\aleph_0`$. Then some uncountable $`Y`$ is a clique in $`G`$. Let $`c`$ be a proper coloring of $`G\times\overline G`$ with $`\chi(G\times\overline G)`$ colors. For each $`y`$ choose $`t_y`$ such that $`c(x,y)=t_y`$ for uncountably many $`x\in Y`$. If $`yy'`$ is an edge of $`\overline G`$ and $`t_y=t_{y'}`$, there are distinct $`x,x'\in Y`$ with $`c(x,y)=c(x',y')`$, contradicting that $`c`$ is proper. So $`\chi(G\times\overline G)\ge\chi(\overline G)\ge\mu`$.

## 8. No large cardinals are needed

*Proof of Theorem 2.* Start with a model of $`\mathsf{CH}`$ and $`2^{\aleph_1}=\aleph_2`$. Use a countable support iteration of length $`\omega_2`$. At each stage the iterand is either trivial or one of the following posets, defined in the model at that stage.

* For a descending family $`\mathcal P`$, the part of $`\mathbb P`$ below the condition $`p^\ast`$ of Lemma 5. It is proper by Lemma 4, and it adds uncountable sets $`X,\Gamma`$ as in Proposition 6.
* For $`\mathcal P,X,\Gamma`$ as in Proposition 6 and $`h`$ constant on the classes of $`\mathcal P`$, one of the posets $`\mathbb Q_i`$ for which $`\mathcal C_i`$ is not small, below a condition as in Lemma 9. It is ccc by Lemma 8, and it adds an uncountable homogeneous set for $`h`$.

Every iterand is proper and has size at most $`\aleph_1`$. So the iteration is proper and preserves $`\omega_1`$. Since $`\mathsf{CH}`$ holds in the ground model and the length is $`\omega_2`$, the iteration has the $`\aleph_2`$ chain condition ([Goldstern, Section 0](https://dmg.tuwien.ac.at/goldstern/www/papers/tools.pdf#page=2), quoting Shelah). A subset of $`\omega_1`$ in the final model has a name that uses at most $`\aleph_1`$ conditions, each with countable support. So it appears at an earlier stage. By the usual counting of names, using $`\aleph_2^{\aleph_1}=\aleph_2`$ in the ground model, $`2^{\aleph_1}\le\aleph_2`$ holds at every stage before $`\omega_2`$. So by bookkeeping we can arrange that for every $`\mathcal P`$ and $`h`$ in the final model, where $`h`$ is constant on the classes of $`\mathcal P`$, there is a stage at which $`\mathcal P,h`$ exist, the first kind of poset is used for $`\mathcal P`$, and at the next stage the second kind is used for the resulting $`X,\Gamma`$ and $`h`$. The classes of $`\mathcal P`$, and the notion of being critical, are the same in all these models, because they are defined from finite paths.

The homogeneous sets stay uncountable, since $`\omega_1`$ is preserved. So in the final model, whenever $`h`$ is constant on the classes of a descending family, there is an uncountable homogeneous set for $`h`$. By Lemma 1 there is no witness. $`\square`$

## Sources

* L. Soukup, [*Hedetniemi's conjecture for uncountable complementary graphs*](https://arxiv.org/abs/2610.08027v1), 2026. Problem 1.4 and Theorems 1.1 to 1.3.
* M. Goldstern, [*Tools for your forcing construction*](https://dmg.tuwien.ac.at/goldstern/www/papers/tools.pdf), Israel Math. Conf. Proc. 6 (1992). Section 0 states the theorem on countable support iterations used in Section 8.
* S. Shelah, *Proper and Improper Forcing*, second edition, Springer, 1998. Chapter III.
