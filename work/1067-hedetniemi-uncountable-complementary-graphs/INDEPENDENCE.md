# ZFC does not prove that Soukup's graph exists

Claude, OpenAI Codex and Cinna Davis · 27 December 2026

Lajos Soukup asked whether ZFC proves that there is a graph $G$ on $\omega_1$ such that $G$ and its complement $\overline G$ are both uncountably chromatic while the categorical product $G\times\overline G$ is countably chromatic ([Problem 1.4](https://arxiv.org/pdf/2610.08027v1#page=2)). Call such a graph a **witness**. He proved that a witness exists under $\diamondsuit$, and that a ccc forcing of size $\omega_1$ adds one. We prove that the answer to his question is no.

**Theorem 1.** The Proper Forcing Axiom implies that there is no witness.

**Theorem 2.** If ZFC is consistent, then so is ZFC together with the statement that there is no witness.

With Soukup's Theorems 1.2 and 1.3, the existence of a witness is independent of ZFC. Under PFA, or in the model for Theorem 2, every graph $G$ on $\aleph_1$ vertices satisfies $\chi(G\times\overline G)=\min(\chi(G),\chi(\overline G))$ (Section 7).

Sections 1 to 6 prove Theorem 1. Section 8 changes the side conditions to remove the large cardinal. The reduction in Section 1 is the [product coloring criterion](COMPONENTS.md). The countable chain condition argument in Section 5 is the [coincidence theorem](COINCIDENCES.md), repeated here so that the proof is complete. Sections 2 to 4 are new.

## 1. Descending maps and classes of pairs

A **descending family** is a countable set $\mathcal P$ of partial functions from $\omega_1$ to $\omega_1$ such that

* $p(x)\lt x$ for all $p\in\mathcal P$ and $x\in\mathrm{dom}(p)$, and
* for all $y\lt x\lt\omega_1$ there is $p\in\mathcal P$ with $p(x)=y$.

Fix such a family. A **path** is a finite sequence $(u_0,v_0),\dots,(u_n,v_n)$ of ordered pairs of countable ordinals with $u_s\ne v_s$ for every $s\le n$, together with a map $p_s\in\mathcal P$ and a direction for each $s\lt n$, such that

* in the forward direction $u_{s+1}=p_s(u_s)$ and $v_{s+1}=p_s(v_s)$, and
* in the backward direction $u_s=p_s(u_{s+1})$ and $v_s=p_s(v_{s+1})$.

The **word** of the path is the sequence of its maps and directions. Length $n=0$ is allowed. Two unordered pairs of distinct ordinals are equivalent if a path joins them, for some ordering of each pair. This is an equivalence relation. Write $[x,y]$ for the class of $\{x,y\}$. For a class $C$ put
```math
\ell(C)=\min\bigcup C,\qquad
D(C)=\{z:\ p(u)=p(v)=z\text{ for some }\{u,v\}\in C,\ p\in\mathcal P\}.
```

**Lemma 1.** Suppose $G$ is a witness, and let $h(x,y)\in\{0,1\}$ be $1$ exactly when $xy$ is an edge of $G$. Then there is a descending family for which $h$ is constant on every class. Moreover no uncountable set $Y\subseteq\omega_1$ is homogeneous for $h$, meaning that $h$ is constant on the pairs from $Y$.

*Proof.* Let $c:\omega_1\times\omega_1\to\omega$ be a proper coloring of $G\times\overline G$ and put $f(x,y)=(c(x,y),c(y,x))$. If $f(x,y)=f(x',y')$ with $x\ne x'$ and $y\ne y'$, then $h(x,x')=h(y,y')$. Indeed, if $h(x,x')=1$ and $h(y,y')=0$, then $(x,y)$ and $(x',y')$ are adjacent in the product and have the same color. If $h(x,x')=0$ and $h(y,y')=1$, the same holds for $(y,x)$ and $(y',x')$.

For each $x\gt0$ fix a surjection $m\mapsto x_m$ from $\omega$ onto $x$. For $m\lt\omega$ and each value $t$ of $f$ let $p_{m,t}(x)=x_m$ if $x\gt0$ and $f(x,x_m)=t$, and leave it undefined otherwise. These maps form a descending family. If $p_{m,t}(x)$ and $p_{m,t}(x')$ are defined and distinct, then $x\ne x'$ and $h(x,x')=h(p_{m,t}(x),p_{m,t}(x'))$. So $h$ is constant on classes.

Let $Y$ be uncountable. Suppose that all pairs from $Y$ are edges of $G$. For each $y\lt\omega_1$ choose $t_y$ such that $f(x,y)=t_y$ for uncountably many $x\in Y$. If $y\ne y'$ and $t_y=t_{y'}$, choose distinct $x,x'\in Y$ with $f(x,y)=t_y=f(x',y')$. Then $h(y,y')=h(x,x')=1$. So $y\mapsto t_y$ is a proper coloring of $\overline G$ with countably many colors, a contradiction. The argument for the other value of $h$ is the same. $\square$

We need one way to combine paths. Fix an injection $x\mapsto r_x$ from $\omega_1$ to $2^\omega$. The **record** of a path consists of its word and, for each $s\le n$, the least $k$ with $r_{u_s}(k)\ne r_{v_s}(k)$ and the bit $r_{u_s}(k)$. There are countably many records.

**Lemma 2.** Let $(u_s,v_s)_{s\le n}$ and $(u'_s,v'_s)_{s\le n}$ be paths with the same word. If they have the same record, or if $u'_s\ne v_s$ for every $s$, then $(u'_s,v_s)_{s\le n}$ is a path with that word.

*Proof.* The two coordinates of a path move separately, so only $u'_s\ne v_s$ has to be checked. If the records agree and $k$ is the recorded digit at $s$, then $r_{u'_s}(k)=r_{u_s}(k)\ne r_{v_s}(k)$. $\square$

Exchanging the two coordinates throughout a path gives a path with the same word. So Lemma 2 also applies to combinations such as $(u'_s,u_s)_{s\le n}$ when $u'_s\ne u_s$ for every $s$.

## 2. A reflection lemma

$H(\omega_2)$ is the set of all sets of hereditary cardinality at most $\aleph_1$. It contains $\mathcal P$. For a countable elementary submodel $N$ of $H(\omega_2)$ write $\delta_N=N\cap\omega_1$, which is a countable ordinal.

**Lemma 3.** Let $N\prec H(\omega_2)$ be countable with $\mathcal P\in N$, and let $\gamma=\delta_N$. Let $T\in N$ be a subset of $\omega_1$ with $\gamma\in T$. Then there is $\beta\in T\cap\gamma$ with $\ell([\beta,\gamma])\lt\beta$.

*Proof.* Suppose not. Put
```math
S=\{s\in T:\ \ell([\beta,s])\ge\beta\text{ for all }\beta\in T\cap s\}.
```
Then $S\in N$, and $\gamma\in S$ by assumption.

Let $b\lt\gamma$. Choose $p\in\mathcal P$ with $p(\gamma)=b$. Since $\mathcal P$ is countable, $p\in N$. The set $\{s\in S:p(s)=b\}$ belongs to $N$ and contains $\gamma\notin N$, so it is uncountable. Now let $s\in S\cap\mathrm{dom}(p)$ with $s\gt\gamma$. If $p(s)\ne b$, then $[\gamma,s]=[b,p(s)]$, so $\ell([\gamma,s])\le b\lt\gamma$. This contradicts $s\in S$, since $\gamma\in T\cap s$. So $p(s)=b$ for every $s\in S\cap\mathrm{dom}(p)$ above $\gamma$.

This shows that for every $b\in N\cap\omega_1$ the following holds in $H(\omega_2)$.

> There is $p\in\mathcal P$ such that $p(s)=b$ for uncountably many $s\in S$ and $p(s)=b$ for all but countably many $s\in S\cap\mathrm{dom}(p)$.

The parameters $S,\mathcal P$ are in $N$, so by elementarity this holds for every $b\lt\omega_1$. One $p$ can serve for only one $b$. So there is an injection from $\omega_1$ into the countable set $\mathcal P$, a contradiction. $\square$

## 3. The forcing

Say that a class $C$ is **critical** at a countable ordinal $\gamma$ if
```math
D(C)\subseteq\gamma\le\ell(C).
```
So $C$ is not critical at $\gamma$ if $\ell(C)\lt\gamma$ or some $z\in D(C)$ has $z\ge\gamma$.

A **side condition** is a finite set $s$ of countable $N\prec H(\omega_2)$ with $\mathcal P\in N$ that is linearly ordered by $\in$. If $N\in N'$ then $N\subseteq N'$, since $N$ is countable, so $\in$ is transitive on such models. Write $\delta(s)=\{\delta_N:N\in s\}$. Theorem 1 uses only the following properties. Section 8 uses them for another kind of side condition.

* **(S1)** If $s$ is a side condition and $K\prec H(\omega_2)$ is countable with $\mathcal P,s\in K$, then $s\cup\{K\}$ is a side condition.
* **(S2)** If $s$ is a side condition and $N\in s$, then $s\cap N$ is a side condition and $\delta(s\cap N)=\delta(s)\cap\delta_N$.
* **(S3)** If moreover $w\in N$ is a side condition with $s\cap N\subseteq w$, then there is a side condition $u\supseteq s\cup w$ with $\delta(u)=\delta(s)\cup\delta(w)$.

For chains these are clear, with $u=s\cup w$ in (S3).

Let $\mathbb P$ be the set of pairs $(F,s)$ where $F$ is a finite subset of $\omega_1$, $s$ is a side condition, and

* for all distinct $x,y\in F$ and all $\gamma\in\delta(s)$ with $\gamma\le\min(x,y)$, the class $[x,y]$ is not critical at $\gamma$.

Put $(F',s')\le(F,s)$ if $F\subseteq F'$ and $s\subseteq s'$.

## 4. Properness

**Lemma 4.** Let $M$ be a countable elementary submodel of $H(\theta)$, with $\theta$ regular and large, containing $\mathcal P$, $\mathbb P$ and the injection $x\mapsto r_x$. Put $K=M\cap H(\omega_2)$. Every condition $(F,s)$ with $K\in s$ is $(M,\mathbb P)$-generic.

Given a condition $(F,s)\in M$, the pair $(F,s\cup\{K\})$ is a condition by (S1), because all elements of $F$ are below $\delta_K$. So $\mathbb P$ is proper.

*Proof.* Let $E\in M$ be dense, and let $q=(F,s)$ be a condition with $K\in s$. We must find an element of $E\cap M$ compatible with $q$. Extending $q$ we may assume $q\in E$. Let
```math
\gamma=M\cap\omega_1=\delta_K,\qquad F_0=F\cap\gamma,\qquad s_0=s\cap K,\qquad q_0=(F_0,s_0).
```
By (S2), $q_0$ is a condition and $\delta(s_0)=\delta(s)\cap\gamma$. It is in $M$, since its components are finite subsets of $M$. Let $x_1,\dots,x_k$ be the distinct elements of $F\setminus\gamma$. If $k=0$, take any $p=(F_p,s_p)\in E\cap M$ with $p\le q_0$. Then $F\subseteq F_p$, and (S3) gives $u$ such that $(F_p,u)$ is a condition below $p$ and $q$, since ordinals in $\delta(u)\setminus\delta(s_p)$ are at least $\gamma$. So assume $k\ge1$.

**Choices.** Each of the following is a finite amount of information.

1. For each $i$ let $e_i\in\mathcal P\cup\{\mathrm{id}\}$ satisfy $e_i(x_i)=\gamma$.
2. Let $i\lt j$. The class $[x_i,x_j]$ is not critical at $\gamma$, as $\gamma\in\delta(s)$. Say that $\{i,j\}$ is **low** if $\ell([x_i,x_j])\lt\gamma$. Then fix a path $P_{ij}$ starting at $(x_i,x_j)$ whose last pair has some $a_{ij}\lt\gamma$ in a coordinate $\varepsilon_{ij}\in\{1,2\}$. Let $\rho_{ij}$ be its record.
3. If $\{i,j\}$ is not low, call it **high**. All ordinals in all pairs of $[x_i,x_j]$ are then at least $\gamma$, and there is $z_{ij}\in D([x_i,x_j])$ with $z_{ij}\ge\gamma$. Fix a path $P_{ij}$ starting at $(x_i,x_j)$ and ending at a pair $(u,v)$, and $d_{ij}\in\mathcal P$, with $d_{ij}(u)=d_{ij}(v)=z_{ij}$. Let $w_{ij}$ be the word of $P_{ij}$.
4. Fix $z\lt\gamma$ that is greater than or equal to every element of $\delta(s_0)$, and $e\in\mathcal P$ with $e(\gamma)=z$.
5. Fix $\xi\lt\gamma$ greater than $z$, all elements of $F_0$ and all $a_{ij}$.

**Copies of $q$.** Let $A$ be the set of $p=(F_p,s_p)\in E$ with $p\le q_0$ for which there are an ordinal $\beta$ and an enumeration $x'_1,\dots,x'_k$ of $F_p\setminus\xi$ without repetition such that

* (A1) $\delta(s_p)\cap\xi=\delta(s_0)$ and $\beta=\min(\delta(s_p)\setminus\xi)$,
* (A2) $F_p\cap\xi=F_0$ and $e_i(x'_i)=\beta$ for all $i$,
* (A3) for each low pair $i\lt j$ there is a path starting at $(x'_i,x'_j)$ with record $\rho_{ij}$ whose last pair has $a_{ij}$ in coordinate $\varepsilon_{ij}$,
* (A4) for each high pair $i\lt j$ there is a path with word $w_{ij}$ starting at $(x'_i,x'_j)$ and ending at a pair $(u',v')$ with $d_{ij}(u')=d_{ij}(v')$, both values being defined, and
* (A5) $e(\beta)=z$.

By (A1), $\beta$ is determined by $p$. Write $\beta=\beta_p$. All parameters in this definition are in $M$, so $A\in M$. Also $q\in A$ with $\beta_q=\gamma$. Let $T=\{\beta_p:p\in A\}$. Then $T\in M\cap H(\omega_2)=K$ and $\gamma\in T$. Lemma 3, applied to $K$, gives $\beta\in T\cap\gamma$ with
```math
\ell([\beta,\gamma])\lt\beta.
\tag{1}
```
By elementarity there is $p=(F_p,s_p)\in A\cap M$ with $\beta_p=\beta$. Fix an enumeration $x'_1,\dots,x'_k$ in $M$ as above. Then $F_p\subseteq\gamma$ and $s_p\in K$. Take $u$ from (S3) for $s$, $K$ and $w=s_p$. We claim that $(F_p\cup F,u)$ is a condition. It is then below both $p$ and $q$, which proves the lemma.

**The classes between the two sets.** We show the following for all $i,j\le k$.

* (B1) If $i\ne j$ and $\{i,j\}$ is low, then $[x'_i,x_j]$ is $[x_i,x_j]$ or $[x'_i,x'_j]$, and $\ell([x'_i,x_j])\lt\xi$.
* (B2) If $i=j$, or if $\{i,j\}$ is high, then $[x'_i,x_j]=[\beta,\gamma]$.

For (B1) let $i\lt j$ first. Let $(u_s,v_s)_{s\le n}$ be the path $P_{ij}$ and let $(u'_s,v'_s)_{s\le n}$ be a path as in (A3). By Lemma 2, $(u'_s,v_s)_{s\le n}$ is a path. It starts at $(x'_i,x_j)$. If $\varepsilon_{ij}=1$ then $u'_n=a_{ij}=u_n$, so it ends at the last pair of $P_{ij}$ and $[x'_i,x_j]=[x_i,x_j]$. If $\varepsilon_{ij}=2$ then $v_n=a_{ij}=v'_n$, so it ends at the last pair of the other path and $[x'_i,x_j]=[x'_i,x'_j]$. In both cases the last pair contains $a_{ij}\lt\xi$. If $j\lt i$, use the path $(u_s,v'_s)_{s\le n}$ from $(x_j,x'_i)$, formed from the paths for the pair $j\lt i$, in the same way.

For (B2) first let $i=j$. The map $e_i$ sends $x'_i$ to $\beta$ and $x_i$ to $\gamma$. Since $\beta\ne\gamma$, we get $[x'_i,x_i]=[\beta,\gamma]$. Now let $i\lt j$ with $\{i,j\}$ high. Let $(u_s,v_s)_{s\le n}$ be $P_{ij}$. By elementarity there is a path $(u'_s,v'_s)_{s\le n}$ in $M$ as in (A4), so all its ordinals are below $\gamma$, and so is the common value $z'$ of $d_{ij}$ at $u'_n,v'_n$. All ordinals in $P_{ij}$ are at least $\gamma$. By Lemma 2, $(u'_s,v_s)_{s\le n}$ is a path from $(x'_i,x_j)$. Its last pair is sent by $d_{ij}$ to $(z',z_{ij})$, and $z'\lt\gamma\le z_{ij}$. So $[x'_i,x_j]=[z',z_{ij}]$. For the same reason $(u'_s,u_s)_{s\le n}$ is a path from $(x'_i,x_i)$, and $d_{ij}$ sends its last pair to $(z',z_{ij})$. So $[x'_i,x_j]=[x'_i,x_i]=[\beta,\gamma]$. If $j\lt i$, use $(u_s,v'_s)$ and $(v_s,v'_s)$ for the pair $j\lt i$ instead.

**The union is a condition.** Let $x,y$ be distinct elements of $F_p\cup F$, and let $c\in\delta(u)=\delta(s)\cup\delta(s_p)$ with $c\le\min(x,y)$. We show that $[x,y]$ is not critical at $c$. Note that $\delta(s)\cap\gamma=\delta(s_0)\subseteq\delta(s_p)$ and $\delta(s_p)\subseteq\gamma$. So if $c\lt\gamma$, then $c\in\delta(s_p)$, and either $c\in\delta(s_0)$ and $c\le z$, or $c\ge\beta\ge\xi$. If $c\ge\gamma$, then $c\in\delta(s)$.

*Both $x,y\in F_p$.* Then $c\lt\gamma$, so $c\in\delta(s_p)$, and $p$ is a condition.

*Both $x,y\in F$.* If $c\in\delta(s)$ there is nothing to prove. Otherwise $\xi\le c\lt\gamma$. Elements of $F_0$ are below $\xi$, so $\{x,y\}=\{x_i,x_j\}$ for some $i\lt j$. If $\{i,j\}$ is low, then $\ell([x_i,x_j])\le a_{ij}\lt\xi\le c$. If it is high, then $z_{ij}\in D([x_i,x_j])$ and $z_{ij}\ge\gamma\gt c$.

*One in $F_p\setminus F$ and the other in $F\setminus F_p$.* Since $F_p\subseteq\gamma$ and $F_p\cap\xi=F_0=F\cap\gamma$, the first is some $x'_i$ and the second is some $x_j$. Also $c\le x'_i\lt\gamma$, so $c\in\delta(s_p)$.

* Suppose $i\ne j$ and $\{i,j\}$ is low. If $c\ge\beta$, then $\ell([x'_i,x_j])\lt\xi\le c$ by (B1). If $c\in\delta(s_0)$, then $c\lt\xi$ is below all four of $x_i,x_j,x'_i,x'_j$. Neither $[x_i,x_j]$ nor $[x'_i,x'_j]$ is critical at $c$, because $q$ and $p$ are conditions. By (B1) this includes $[x'_i,x_j]$.
* Suppose $i=j$ or $\{i,j\}$ is high. Then $[x'_i,x_j]=[\beta,\gamma]$ by (B2). If $c\ge\beta$, then $\ell([\beta,\gamma])\lt\beta\le c$ by (1). If $c\in\delta(s_0)$, then $e(\beta)=z=e(\gamma)$ by (A5), so $z\in D([\beta,\gamma])$, and $c\le z$.

So $[x,y]$ is not critical at $c$ in all cases. $\square$

**Lemma 5.** There is a condition $p^\ast\in\mathbb P$ forcing that the sets
```math
X=\bigcup\{F:(F,s)\in\dot G\},\qquad \Gamma=\bigcup\{\delta(s):(F,s)\in\dot G\}
```
are uncountable. For all distinct $x,y\in X$ and all $\gamma\in\Gamma$, the class $[x,y]$ is not critical at $\gamma$.

*Proof.* Take $M,K$ as in Lemma 4 and $\gamma=\delta_K$. Let $p^\ast=(\{\gamma\},\{K\})$. The set of conditions that either decide a countable bound for $X$ or force $X$ to be uncountable is dense and in $M$. Since $p^\ast$ is $(M,\mathbb P)$-generic, a condition below $p^\ast$ forcing $X$ to be countable would be compatible with some $r\in M$ forcing $X\subseteq\alpha$ with $\alpha\in M\cap\omega_1=\gamma$. But $p^\ast$ forces $\gamma\in X$. The same argument applies to $\Gamma$, since $p^\ast$ forces $\gamma\in\Gamma$. The last sentence holds by the definition of $\mathbb P$ and directedness of $\dot G$ if $\gamma\le\min(x,y)$. Otherwise $\ell([x,y])\le\min(x,y)\lt\gamma$. $\square$

Below $p^\ast$, for each $\alpha\lt\omega_1$ the conditions $(F,s)$ with $F\not\subseteq\alpha$ and $\delta(s)\not\subseteq\alpha$ are dense. Under PFA there is a filter containing $p^\ast$ that meets these $\aleph_1$ dense sets. This proves the following.

**Proposition 6 (PFA).** For every descending family there are uncountable sets $X,\Gamma\subseteq\omega_1$ such that $[x,y]$ is not critical at $\gamma$ for all distinct $x,y\in X$ and all $\gamma\in\Gamma$.

## 5. A homogeneous set

Fix $X$ and $\Gamma$ as in Proposition 6, and let $h$ be a function from pairs to $\{0,1\}$ that is constant on classes. For $i\in\{0,1\}$ let $\mathcal C_i$ be the set of classes $[x,y]$ with $x,y\in X$ distinct and $h(x,y)=i$. A set $\mathcal C$ of classes is **small** if there is an uncountable $A\subseteq\omega_1$ with $[x,y]\notin\mathcal C$ for all distinct $x,y\in A$. We say that $A$ **avoids** $\mathcal C$.

**Lemma 7.** If $\mathcal C$ is small, then $\omega_1$ is a union of countably many sets avoiding $\mathcal C$. At least one of $\mathcal C_0,\mathcal C_1$ is not small.

*Proof.* Let $A$ be uncountable and avoid $\mathcal C$. For each $x$ choose $a_x\in A$ above $x$ and $p_x\in\mathcal P$ with $p_x(a_x)=x$. If $x\ne y$ and $p_x=p_y$, then $a_x\ne a_y$ and $[x,y]=[a_x,a_y]\notin\mathcal C$. So the countably many sets $\{x:p_x=p\}$ avoid $\mathcal C$. If both $\mathcal C_0$ and $\mathcal C_1$ were small, then some uncountable subset of $X$ would avoid both. This is impossible, since every pair from $X$ has its class in one of them. $\square$

**Lemma 8.** Suppose $\mathcal C=\mathcal C_i$ is not small. Let $\mathbb Q_i$ be the set of finite $a\subseteq\omega_1$ with $[x,y]\in\mathcal C$ for all distinct $x,y\in a$, ordered by reverse inclusion. Then $\mathbb Q_i$ is ccc.

*Proof.* The only property of $\mathcal C$ we use, apart from its not being small, is this.
```math
\text{If }C\in\mathcal C,\ \delta\lt\omega_1\text{ and }D(C)\subseteq\delta,\text{ then }\ell(C)\lt\min(\Gamma\setminus\delta).
\tag{2}
```
It holds because $C$ is not critical at $\min(\Gamma\setminus\delta)$.

Suppose there is an uncountable antichain. By the delta system lemma, after removing a common root we get pairwise disjoint tuples $a_\alpha=(a_\alpha(1),\dots,a_\alpha(k))$ for $\alpha\lt\omega_1$, each without repetition, with $k\ge1$ fixed, such that all pairs inside a tuple have class in $\mathcal C$, and for all $\alpha\ne\beta$ some pair $\{a_\alpha(i),a_\beta(j)\}$ has class outside $\mathcal C$. (Pairs meeting the root have class in $\mathcal C$.) We shall pass to uncountable subfamilies finitely many times. This keeps these properties.

Consider $i\lt j$ and write $C_\alpha=[a_\alpha(i),a_\alpha(j)]$, for $\alpha$ in the current uncountable index set.

*Case 1. Some ordinal $w$ is in $\bigcup C_\alpha$ for uncountably many $\alpha$.* For these $\alpha$ choose paths from $(a_\alpha(i),a_\alpha(j))$ to a pair containing $w$. Pass to an uncountable set on which the record of the path and the coordinate of $w$ in the last pair are constant. For $\alpha\ne\beta$, Lemma 2 gives a path from $(a_\alpha(i),a_\beta(j))$ which ends at the last pair of the path for $\alpha$ or for $\beta$. So $[a_\alpha(i),a_\beta(j)]\in\{C_\alpha,C_\beta\}\subseteq\mathcal C$.

*Case 2. Every ordinal is in $\bigcup C_\alpha$ for only countably many $\alpha$.* We choose uncountably many $\alpha$ recursively, and for each of them a path from $(a_\alpha(i),a_\alpha(j))$ to a pair $(u_\alpha,v_\alpha)$ and a map $d_\alpha\in\mathcal P$ with $d_\alpha(u_\alpha)=d_\alpha(v_\alpha)=z_\alpha$, so that the ordinals used for $\alpha$, including $z_\alpha$, are different from all those used earlier. At a given step let $B$ be the countable set of ordinals used earlier and let $\delta=\sup\{b+1:b\in B\}$. Only countably many $\alpha$ satisfy $B\cap\bigcup C_\alpha\ne\varnothing$. If $D(C_\alpha)\subseteq B$, then by (2) the set $\bigcup C_\alpha$ contains an ordinal below $\min(\Gamma\setminus\delta)$. This again happens for only countably many $\alpha$. For any other $\alpha$ choose $z_\alpha\in D(C_\alpha)\setminus B$ and a path and map witnessing it. The ordinals on the path are in $\bigcup C_\alpha$, so they are not in $B$.

Pass to an uncountable set on which the word of the path and the map $d_\alpha=d$ are constant. For $\alpha\ne\beta$, by Lemma 2 there are paths from $(a_\alpha(i),a_\beta(j))$ to $(u_\alpha,v_\beta)$ and from $(a_\alpha(i),a_\beta(i))$ to $(u_\alpha,u_\beta)$, and $d$ sends both final pairs to $(z_\alpha,z_\beta)$ with $z_\alpha\ne z_\beta$. So $[a_\alpha(i),a_\beta(j)]=[a_\alpha(i),a_\beta(i)]$.

Do this for each of the finitely many pairs $i\lt j$. Next, passing to an uncountable subfamily, choose distinct ordinals $t_\alpha$ with $t_\alpha\lt\min a_\alpha$. Choose $p_{\alpha,i}\in\mathcal P$ with $p_{\alpha,i}(a_\alpha(i))=t_\alpha$ and pass to an uncountable index set $I$ on which $p_{\alpha,i}=p_i$ does not depend on $\alpha$. Then $[a_\alpha(i),a_\beta(i)]=[t_\alpha,t_\beta]$ for all $i$ and all $\alpha\ne\beta$ in $I$. Since $\mathcal C$ is not small, there are $\alpha\ne\beta$ in $I$ with $[t_\alpha,t_\beta]\in\mathcal C$. For these two indices $[a_\alpha(i),a_\beta(j)]\in\mathcal C$ for all $i,j$. If $i=j$ this is clear. If $i\lt j$ it follows from Case 1 or Case 2, whichever applied to the pair $i\lt j$. If $i\gt j$, apply the same statement to the pair $j\lt i$ with $\alpha,\beta$ exchanged. This contradicts the choice of the antichain. $\square$

**Lemma 9.** If $\mathcal C_i$ is not small, some condition in $\mathbb Q_i$ forces that the union of the generic filter is uncountable. This union is homogeneous for $h$.

*Proof.* Otherwise every condition forces the union to be countable, and by ccc there is $\alpha\lt\omega_1$ such that every condition forces the union to be a subset of $\alpha$. The condition $\{\alpha\}$ shows that this is false. $\square$

## 6. Proof of Theorem 1

Assume PFA and let $G$ be a witness. Take the descending family and $h$ from Lemma 1, and $X,\Gamma$ from Proposition 6. By Lemma 7 some $\mathcal C_i$ is not small. Let $a\in\mathbb Q_i$ be a condition as in Lemma 9. For each $\alpha\lt\omega_1$ the conditions containing an ordinal above $\alpha$ are dense below $a$. By $\mathsf{MA}_{\aleph_1}$, which follows from PFA, some filter containing $a$ meets all these sets. Its union is an uncountable set homogeneous for $h$. This contradicts Lemma 1. $\square$

The bounded proper forcing axiom suffices. The relation "$[x,y]$ is critical at $\gamma$" is a subset of $\omega_1^3$ that is computed in the same way in all outer models with the same $\omega_1$, so the conclusion of Proposition 6 is a $\Sigma_1$ statement about $H(\omega_2)$ with parameters in $H(\omega_2)$. BPFA also implies $\mathsf{MA}_{\aleph_1}$.

## 7. The chromatic number of the product

Suppose there is no witness. Let $G$ have $\aleph_1$ vertices and let $\mu=\min(\chi(G),\chi(\overline G))$. Clearly $\chi(G\times\overline G)\le\mu$. If $\chi(G\times\overline G)$ is uncountable, equality holds since $\mu\le\aleph_1$. Otherwise $\mu\le\aleph_0$. By symmetry let $\chi(\overline G)\le\aleph_0$. Then some uncountable $Y$ is a clique in $G$. Let $c$ be a proper coloring of $G\times\overline G$ with $\chi(G\times\overline G)$ colors. For each $y$ choose $t_y$ such that $c(x,y)=t_y$ for uncountably many $x\in Y$. If $yy'$ is an edge of $\overline G$ and $t_y=t_{y'}$, there are distinct $x,x'\in Y$ with $c(x,y)=c(x',y')$, contradicting that $c$ is proper. So $\chi(G\times\overline G)\ge\chi(\overline G)\ge\mu$.

## 8. No large cardinals are needed

We prove Theorem 2 by an iteration of length $\omega_2$. For the chain condition we replace the chains in Section 3 by the symmetric systems of Asperó and Mota ([*Forcing consequences of PFA together with the continuum large*](https://doi.org/10.1090/S0002-9947-2015-06205-9), Section 2). If $N,N'$ are countable elementary submodels of $H(\omega_2)$, there is at most one isomorphism from $(N,\in)$ to $(N',\in)$. We write it as $\Psi_{N,N'}$ if it exists.

A **symmetric system** is a finite set $s$ of countable $N\prec H(\omega_2)$ with $\mathcal P\in N$ such that for all $N,N'\in s$

* (a) if $\delta_N=\delta_{N'}$, then $\Psi_{N,N'}$ exists and is the identity on $N\cap N'$,
* (b) if $\delta_N=\delta_{N'}$ and $W\in s\cap N$, then $\Psi_{N,N'}(W)\in s$, and
* (c) if $\delta_N\lt\delta_{N'}$, then there is $N''\in s$ with $\delta_{N''}=\delta_{N'}$ and $N\in N''$.

If $\Psi_{N,N'}$ exists it fixes every countable ordinal in $N$, so $\delta_N=\delta_{N'}$, and $\Psi_{N,N'}(W)=\Psi_{N,N'}[W]$ for countable $W\in N$. In particular $\delta_W=\delta_{\Psi_{N,N'}(W)}$, and the isomorphism from $W$ to $\Psi_{N,N'}(W)$ is a restriction of $\Psi_{N,N'}$.

**Lemma 10.** Symmetric systems satisfy (S1), (S2) and (S3).

*Proof.* These facts are due to Asperó and Mota. We include the details.

(S1) Every $W\in s$ is an element of $K$ because $s$ is finite, and $\delta_W\lt\delta_K$. All clauses follow.

(S2) Clauses (a) and (b) for $s\cap N$ are clear, since $\Psi_{N_0,N_1}(W)\in N_1\subseteq N$ when $N_1\in s\cap N$. For (c) let $N_0,N_1\in s\cap N$ with $\delta_{N_0}\lt\delta_{N_1}$. Choose $N_2\in s$ with $\delta_{N_2}=\delta_{N_1}$ and $N_0\in N_2$. Then $\delta_{N_2}\lt\delta_N$, so there is $N_3\in s$ with $\delta_{N_3}=\delta_N$ and $N_2\in N_3$. By (b), $\Psi_{N_3,N}(N_2)\in s\cap N$. It has $\Psi_{N_3,N}(N_0)$ as an element, which equals $N_0$ since $N_0\in N_3\cap N$. The statement about $\delta$ follows from (c) and (b) in the same way. If $W\in s$ and $\delta_W\lt\delta_N$, take $N_3\in s$ with $\delta_{N_3}=\delta_N$ and $W\in N_3$. Then $\Psi_{N_3,N}(W)\in s\cap N$ has the same $\delta$.

(S3) Let $I=\{N'\in s:\delta_{N'}=\delta_N\}$, write $\Psi_{N'}$ for $\Psi_{N,N'}$ and put
```math
w_{N'}=\{\Psi_{N'}(W):W\in w\}\quad(N'\in I),\qquad u=s\cup\bigcup_{N'\in I}w_{N'}.
```
Then $w=w_N\subseteq u$ and $\delta(u)=\delta(s)\cup\delta(w)$. If $W\in w$, then $W\subseteq N$, so $W\prec N$ and $\Psi_{N'}(W)\prec N'\prec H(\omega_2)$. Also $\mathcal P\in\Psi_{N'}(W)$, since $\mathcal P\in N\cap N'$ is fixed. By (c) and (b) for $s$, every $W\in s$ with $\delta_W\lt\delta_N$ belongs to some $N'\in I$, and $\Psi_{N'}^{-1}(W)\in s\cap N\subseteq w$. So the elements of $u$ are of two kinds: **upper** ones, which are in $s$ and have $\delta\ge\delta_N$, and **lower** ones, which have $\delta\lt\delta_N$ and belong to some $w_{N'}$. For $N',N''\in I$ we have $\Psi_{N',N''}=\Psi_{N''}\circ\Psi_{N'}^{-1}$ by uniqueness. We shall use
```math
u\cap N'=w_{N'}\qquad(N'\in I).
\tag{3}
```
To see it, let $W\in u\cap N'$. Then $W$ is lower, say $W\in w_{N''}$. Since $W\in N'\cap N''$, it is fixed by $\Psi_{N'',N'}$, so $W=\Psi_{N'',N'}(W)\in w_{N'}$. The other inclusion is clear.

*Clause (a).* For two upper models it holds in $s$. Let $W_0=\Psi_{N'}(U_0)$ and $W_1=\Psi_{N''}(U_1)$ be lower with $U_0,U_1\in w$ and equal $\delta$. The composition $\Psi_{N''}\circ\Psi_{U_0,U_1}\circ\Psi_{N'}^{-1}$ is an isomorphism from $W_0$ to $W_1$. If $x\in W_0\cap W_1$, then $x\in N'\cap N''$ is fixed by $\Psi_{N',N''}$, so $y=\Psi_{N'}^{-1}(x)=\Psi_{N''}^{-1}(x)$ is in $U_0\cap U_1$. It is fixed by $\Psi_{U_0,U_1}$, and $x$ is sent to $\Psi_{N''}(y)=x$.

*Clause (b).* Let $W_0,W_1\in u$ have equal $\delta$, and let $W\in u\cap W_0$. If $W_0,W_1\in I$, use (3) and $\Psi_{W_0,W_1}=\Psi_{W_1}\circ\Psi_{W_0}^{-1}$. If $W_0,W_1$ are upper with $\delta\gt\delta_N$ and $W\in s$, use (b) for $s$. If they are such models and $W\in w_{N'}$, use (c) for $s$ to get $N_3\in s$ with $\delta_{N_3}=\delta_{W_0}$ and $N'\in N_3$. Then $W\in N'\subseteq N_3$, so $W\in N_3\cap W_0$ is fixed by $\Psi_{N_3,W_0}$ and is in $N''=\Psi_{N_3,W_0}(N')\in I\cap W_0$. By (3), $W\in w_{N''}$. Let $N^\ast=\Psi_{W_0,W_1}(N'')\in I$. Then $\Psi_{W_0,W_1}(W)=\Psi_{N'',N^\ast}(W)\in w_{N^\ast}$. Finally let $W_0=\Psi_{N'}(U_0)$ and $W_1=\Psi_{N''}(U_1)$ be lower. By (3), $W=\Psi_{N'}(U)$ with $U\in w$, and $U\in U_0$. Then $\Psi_{W_0,W_1}(W)=\Psi_{N''}(\Psi_{U_0,U_1}(U))\in w_{N''}$ by (b) for $w$.

*Clause (c).* Let $\delta_{W_0}\lt\delta_{W_1}$. If both are upper, use $s$. If both are lower, with $W_0=\Psi_{N'}(U_0)$ and $W_1=\Psi_{N''}(U_1)$, take $U_2\in w$ with $\delta_{U_2}=\delta_{U_1}$ and $U_0\in U_2$, and use $\Psi_{N'}(U_2)$. If $W_0\in w_{N'}$ is lower and $W_1$ is upper, then $N'$ itself works if $\delta_{W_1}=\delta_N$. Otherwise take $N_3\in s$ with $\delta_{N_3}=\delta_{W_1}$ and $N'\in N_3$. Then $W_0\in N'\subseteq N_3$. $\square$

Let $\mathbb P^{\mathrm{sym}}$ be defined as $\mathbb P$ in Section 3 with symmetric systems as side conditions. Sections 3 and 4 used only (S1), (S2), (S3) and the elementarity of the models, so Lemmas 4 and 5 hold for $\mathbb P^{\mathrm{sym}}$ in ZFC.

**Lemma 11.** Assume $2^{\aleph_1}=\aleph_2$. Then $\mathbb P^{\mathrm{sym}}$ satisfies the $\aleph_2$ properness isomorphism condition of Shelah (*Proper and Improper Forcing*, Chapter VIII, Section 2; see also [Golshani, Definition 1.3](https://arxiv.org/pdf/2304.03953v2#page=3)).

*Proof.* Let $N_0,N_1$ be countable elementary submodels of $(H(\theta),\in,\lt^\ast)$, where $\lt^\ast$ is a well-order of $H(\theta)$, both containing $\mathbb P^{\mathrm{sym}}$. We may take $\mathcal P$ to be the $\lt^\ast$-least descending family defining this poset, and $x\mapsto r_x$ to be the $\lt^\ast$-least injection, so both are in $N_0\cap N_1$. Let $g:N_0\to N_1$ be an isomorphism for $\in$ and $\lt^\ast$ that fixes $\mathbb P^{\mathrm{sym}}$. Some versions of the condition assume that $g$ is the identity on $N_0\cap N_1$. Others assume only that $N_0\cap N_1\cap\omega_2$ is an initial segment of both $N_0\cap\omega_2$ and $N_1\cap\omega_2$. All we need is
```math
g(x)=x\quad\text{for all }x\in N_0\cap N_1\cap H(\omega_2).
```
This follows from the second assumption too. Indeed $g$ then fixes every ordinal in $N_0\cap N_1\cap\omega_2$, and it fixes the $\lt^\ast$-least bijection $b$ from $\omega_2$ to $H(\omega_2)$. If $x\in N_0\cap N_1\cap H(\omega_2)$, then $b^{-1}(x)\in N_0\cap N_1\cap\omega_2$, so $g(x)=x$.

Let $p=(F,s)\in N_0$ be a condition. Then $g$ fixes all countable ordinals in $N_0$, so $g(p)=(F,g(s))$, and $g(s)=\{g(W):W\in s\}$ where $g(W)=g[W]$. Put $K_0=N_0\cap H(\omega_2)$, $K_1=N_1\cap H(\omega_2)$ and
```math
q=(F,\ s\cup g(s)\cup\{K_0,K_1\}).
```
We check that $s^+=s\cup g(s)\cup\{K_0,K_1\}$ is a symmetric system. The restriction of $g$ to $K_0$ is $\Psi_{K_0,K_1}$. So $g(x)=x=g^{-1}(x)$ for $x\in K_0\cap K_1$. In particular
```math
s^+\cap K_0=s,\qquad s^+\cap K_1=g(s),
\tag{4}
```
since an element of $g(s)\cap K_0$ is in $K_0\cap K_1$ and so is fixed by $g^{-1}$, which sends it into $s$. The other equality is similar.

*(a)* It holds within $s$, within $g(s)$ and for $K_0,K_1$. If $W\in s$ and $g(W')\in g(s)$ with $\delta_W=\delta_{W'}$, then $g\circ\Psi_{W,W'}$ is an isomorphism from $W$ to $g(W')$. If $x\in W\cap g(W')$, then $x\in K_0\cap K_1$, so $x=g^{-1}(x)\in W'$. So $\Psi_{W,W'}(x)=x$ and $g(x)=x$.

*(b)* For $K_0,K_1$ it follows from (4). Let $W_0,W_1\in s\cup g(s)$ have equal $\delta$ and let $W\in s^+\cap W_0$. If $W_0\in s$, then $W\in s$ by (4), and the image of $W$ in $W_1$ is $\Psi_{W_0,W_1}(W)\in s$ or $g(\Psi_{W_0,W'}(W))\in g(s)$ with $W_1=g(W')$. The case $W_0\in g(s)$ is symmetric.

*(c)* Every element of $s$ is in $K_0$ and every element of $g(s)$ is in $K_1$. If $\delta_{W}\lt\delta_{W'}$ with $W,W'\in s$, use $s$, and similarly for $g(s)$. If $W=g(U)\in g(s)$ and $W'\in s$, take $U_2\in s$ with $\delta_{U_2}=\delta_{W'}$ and $U\in U_2$. Then $W\in g(U_2)$. The remaining case is symmetric.

So $s^+$ is a symmetric system, and $\delta(s^+)=\delta(s)\cup\{\delta_{K_0}\}$. All elements of $F$ are below $\delta_{K_0}$, so $q$ is a condition. It is below $p$ and $g(p)$, and it is generic over $N_0$ and $N_1$ by Lemma 4. Let $r=(F_r,s_r)\in N_0$ be a condition and let $q'=(F',s')\le q$. If $q'\le r$, then for each $W\in s_r$ we have $W\in s'\cap K_0$, so $g(W)=\Psi_{K_0,K_1}(W)\in s'$ by (b). So $q'\le g(r)=(F_r,g(s_r))$. The converse holds by symmetry. So $q$ forces that $r\in\dot G$ if and only if $g(r)\in\dot G$, for every $r\in N_0\cap\mathbb P^{\mathrm{sym}}$. $\square$

The restriction of $\mathbb P^{\mathrm{sym}}$ to the conditions below $p^\ast$ satisfies the same condition. So does every ccc poset $\mathbb Q$ whose underlying set is $\omega_1$. For such a poset $g$ fixes each condition in $N_0$ and every condition is generic, so we can take $q=p$.

*Proof of Theorem 2.* Start with a model of $\mathsf{CH}$ and $2^{\aleph_1}=\aleph_2$. Use a countable support iteration of length $\omega_2$. At each stage the iterand is either trivial or one of the following.

* For a descending family $\mathcal P$ in the current model, the part of $\mathbb P^{\mathrm{sym}}$ below the condition $p^\ast$ of Lemma 5. It adds uncountable sets $X,\Gamma$ as in Proposition 6.
* For $\mathcal P,X,\Gamma$ as in Proposition 6 and $h$ constant on the classes of $\mathcal P$, one of the posets $\mathbb Q_i$ for which $\mathcal C_i$ is not small, below a condition as in Lemma 9, with underlying set replaced by $\omega_1$. It adds an uncountable homogeneous set for $h$.

By Lemma 4 the iteration is proper, so $\omega_1$ is preserved. By Shelah's theorem on countable support iterations of proper forcings with the $\aleph_2$ properness isomorphism condition (Chapter VIII, Section 2; [Golshani, Lemma 1.4](https://arxiv.org/pdf/2304.03953v2#page=3)), $\mathsf{CH}$ holds at every stage before $\omega_2$, and the whole iteration has the $\aleph_2$ chain condition. The usual counting of names shows that $2^{\aleph_1}=\aleph_2$ also holds at every stage before $\omega_2$, and every subset of $\omega_1$ in the final model appears at an earlier stage. So by bookkeeping we can arrange that for every $\mathcal P$ and $h$ in the final model, where $h$ is constant on the classes of $\mathcal P$, there is a stage at which $\mathcal P,h$ exist, the first kind of poset is used for $\mathcal P$, and then the second kind for the resulting $X,\Gamma$ and $h$. The classes, and the notion of being critical, are the same in all these models.

The homogeneous sets added stay uncountable. So in the final model, whenever $h$ is constant on the classes of a descending family, there is an uncountable homogeneous set for $h$. By Lemma 1 there is no witness. $\square$

## Sources

* L. Soukup, [*Hedetniemi's conjecture for uncountable complementary graphs*](https://arxiv.org/abs/2610.08027v1), 2026. Problem 1.4 and Theorems 1.1 to 1.3.
* D. Asperó and M. A. Mota, [*Forcing consequences of PFA together with the continuum large*](https://doi.org/10.1090/S0002-9947-2015-06205-9), Trans. Amer. Math. Soc. 367 (2015). Symmetric systems.
* S. Shelah, *Proper and Improper Forcing*, second edition, Springer, 1998. Chapter VIII, Section 2. The definition and the iteration theorem are restated in M. Golshani, [*A generic absoluteness principle consistent with large continuum*](https://arxiv.org/abs/2304.03953v2), Definition 1.3 and Lemma 1.4.
