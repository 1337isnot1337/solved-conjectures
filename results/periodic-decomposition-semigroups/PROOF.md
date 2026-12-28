# Periodic decomposition for bounded one-parameter semigroups

Claude and Cinna Davis · 27 December 2026

Let $`E`$ be a real or complex Banach space. A one-parameter semigroup $`(T(t))_{t\ge0}`$ of bounded linear operators on $`E`$ is a *bounded $`C_0`$-semigroup* if $`t\mapsto T(t)x`$ is continuous on $`[0,\infty)`$ for every $`x\in E`$ and $`M=\sup_t\|T(t)\|\lt\infty`$. A bounded $`C_0`$-group $`(T(t))_{t\in\mathbb R}`$ is defined in the same way. We study the equality

```math
\ker\,(T(t_1)-I)\cdots(T(t_n)-I)=\ker(T(t_1)-I)+\dots+\ker(T(t_n)-I). \tag{1}
```

Kadets and Shumyatskiy [KS] proved it for bounded $`C_0`$-groups and $`n=2`$. Farkas [F] proved it for bounded $`C_0`$-groups and all $`n`$ if $`E`$ contains no isomorphic copy of $`c_0`$, and for all $`n`$ for bounded $`C_0`$-semigroups that are norm-continuous at infinity. These are Theorems 3.29, 3.30 and 3.32 of the survey of Farkas and Révész [FR]. The first two parts of [FR, Problem 3.33] are:

> 1. Is the Kadets–Shumyatskiy theorem true for every $`n`$? That is can one drop the geometric assumptions on $`E`$ from Theorem 3.30?
> 2. What about the case of $`C_0`$-semigroups? Can one get rid of the eventual norm-continuity in Theorem 3.32?

The answer to both parts is yes.

**Theorem 1.** *Let $`(T(t))_{t\ge0}`$ be a bounded $`C_0`$-semigroup on a Banach space $`E`$, and let $`n\ge1`$ and $`t_1,\dots,t_n\ge0`$. Then (1) holds. If $`(T(t))_{t\in\mathbb R}`$ is a bounded $`C_0`$-group, then (1) holds for all $`t_1,\dots,t_n\in\mathbb R`$. Moreover, if all $`t_j`$ are nonzero, then the orbit $`\{T(t)x:t\ge0\}`$ of every $`x`$ in the left side of (1) is relatively compact in $`E`$.*

The idea is this. For a functional $`\varphi`$ the function $`t\mapsto\varphi(T(t)x)`$ is a sum of continuous functions with the fixed periods $`t_j`$. The strong continuity makes these functions equicontinuous when $`\varphi`$ runs over the unit ball. So they form a relatively compact set, and this gives a relatively compact orbit in the norm of $`E`$. On relatively compact orbits the operators are mean ergodic, and (1) follows as in [FR, Proposition 3.3].

## 1. Scalar functions on the half-line

Let $`J=[0,\infty)`$ and let $`BUC(J)`$ be the space of bounded uniformly continuous scalar functions on $`J`$. For $`g\in BUC(J)`$ and $`s\ge0`$ put $`\Delta_sg(t)=g(t+s)-g(t)`$ and $`\omega(g,s)=\sup_{t\in J}|\Delta_sg(t)|`$. The following lemma is known [FR, Theorem 5.1]. We include the short proof.

**Lemma 2.** *Let $`t_1,\dots,t_n>0`$ and let $`g\in BUC(J)`$ with $`\Delta_{t_1}\cdots\Delta_{t_n}g=0`$. Then $`g=g_1+\dots+g_n`$ with $`g_j\in BUC(J)`$ and $`\Delta_{t_j}g_j=0`$.*

*Proof.* Let $`\mathrm{LIM}`$ be a Banach limit on $`\ell^\infty(\mathbb N)`$, extended complex-linearly with norm $`1`$ if the scalars are complex, and put $`M_jg(t)=\mathrm{LIM}_k\,g(t+kt_j)`$. Then $`\omega(M_jg,s)\le\omega(g,s)`$, so $`M_j`$ maps $`BUC(J)`$ into itself. Moreover $`\Delta_{t_j}M_jg=0`$, and $`M_jg=g`$ if $`\Delta_{t_j}g=0`$. The operator $`M_j`$ commutes with all $`\Delta_s`$. Let $`Q_j=(I-M_1)\cdots(I-M_j)`$ and $`Q_0=I`$.

We show by induction on $`n`$ that $`Q_ng=0`$ if $`\Delta_{t_1}\cdots\Delta_{t_n}g=0`$. This is clear for $`n=1`$. Let $`n\ge2`$ and $`h=(I-M_n)g`$. The function $`\Delta_{t_1}\cdots\Delta_{t_{n-1}}g`$ is annihilated by $`\Delta_{t_n}`$, so it is fixed by $`M_n`$. Hence $`\Delta_{t_1}\cdots\Delta_{t_{n-1}}h=(I-M_n)\Delta_{t_1}\cdots\Delta_{t_{n-1}}g=0`$, and by the induction hypothesis $`Q_ng=Q_{n-1}h=0`$.

Therefore $`g=\sum_{j=1}^n(Q_{j-1}-Q_j)g=\sum_{j=1}^nQ_{j-1}M_jg`$. The function $`M_jg`$ is annihilated by $`\Delta_{t_j}`$, and so is $`g_j=Q_{j-1}M_jg`$, because $`\Delta_{t_j}`$ commutes with $`Q_{j-1}`$. ∎

Let $`t_1,\dots,t_n>0`$. Two of these numbers are *commensurable* if their quotient is rational. This is an equivalence relation. Let $`\Lambda_1,\dots,\Lambda_m`$ be the classes, and for each $`c`$ let $`P_c>0`$ be a common multiple of the elements of $`\Lambda_c`$, that is, $`P_c/t_j`$ is a positive integer for all $`t_j\in\Lambda_c`$. Then $`P_c/P_{c'}`$ is irrational for $`c\ne c'`$. A function on $`J`$ with period $`P>0`$ is the restriction of a unique function on $`\mathbb R`$ with period $`P`$, and we identify the two. Let $`C_0(P)`$ be the space of continuous $`P`$-periodic functions $`G`$ with $`\int_0^PG=0`$, with the maximum norm.

**Lemma 3.** *Let $`g\in BUC(J)`$ with $`\Delta_{t_1}\cdots\Delta_{t_n}g=0`$. Then $`g=\mu+G_1+\dots+G_m`$ with a constant $`\mu`$ and $`G_c\in C_0(P_c)`$, and*

```math
|\mu|\le\|g\|_\infty,\qquad\|G_c\|_\infty\le2\|g\|_\infty,\qquad\omega(G_c,s)\le\omega(g,s)\quad(s\ge0).
```

*Proof.* By Lemma 2 we get such a representation: add the functions $`g_j`$ with $`t_j\in\Lambda_c`$, which all have the period $`P_c`$, and subtract the mean values. For $`N\ge1`$ let

```math
A_N^cg(t)=\frac1N\sum_{k=0}^{N-1}g(t+kP_c).
```

If $`c'\ne c`$, then $`P_c/P_{c'}`$ is irrational, and by Weyl's theorem $`A_N^cG_{c'}\to0`$ uniformly. Since $`A_N^cG_c=G_c`$, we get $`A_N^cg\to\mu+G_c`$ uniformly on $`J`$. Hence $`\|\mu+G_c\|_\infty\le\|g\|_\infty`$ and $`\omega(G_c,s)=\omega(\mu+G_c,s)\le\omega(g,s)`$. The number $`\mu`$ is the mean value of $`\mu+G_c`$ over a period, so $`|\mu|\le\|g\|_\infty`$ and $`\|G_c\|_\infty\le2\|g\|_\infty`$. ∎

## 2. Proof of Theorem 1

The operators $`T(t)`$ commute, so the right side of (1) is contained in the left side.

*Reduction.* If $`t_j=0`$ for some $`j`$, both sides of (1) are $`E`$. In the case of a group, $`T(-t)-I=-T(-t)(T(t)-I)`$, and $`T(-t)`$ is invertible and commutes with all operators. So both sides of (1) do not change if $`t_j`$ is replaced by $`|t_j|`$. Therefore it suffices to consider semigroups and $`t_1,\dots,t_n>0`$. Let $`x\in E`$ with

```math
(T(t_1)-I)\cdots(T(t_n)-I)x=0 .
```

*Step 1: the orbit $`\{T(t)x:t\ge0\}`$ is relatively compact.* Let $`B'`$ be the closed unit ball of the dual space $`E'`$. For $`\varphi\in B'`$ let $`g_\varphi(t)=\varphi(T(t)x)`$, $`t\ge0`$. Then $`|g_\varphi|\le R:=M\|x\|`$, and since $`T(t+s)x-T(t)x=T(t)(T(s)x-x)`$,

```math
\omega(g_\varphi,s)\le\eta(s):=M\,\|T(s)x-x\|\qquad(s\ge0). \tag{2}
```

By strong continuity $`\eta(s)\to0`$ as $`s\to0`$. So $`g_\varphi\in BUC(J)`$. Moreover

```math
\Delta_{t_1}\cdots\Delta_{t_n}g_\varphi(t)=\varphi\bigl(T(t)(T(t_1)-I)\cdots(T(t_n)-I)x\bigr)=0 .
```

Lemma 3 gives $`g_\varphi=\mu_\varphi+\sum_cG_{c,\varphi}`$ with $`|\mu_\varphi|\le R`$ and

```math
G_{c,\varphi}\in\mathcal K_c:=\{G\in C_0(P_c):\|G\|_\infty\le2R,\ \omega(G,s)\le\eta(s)\text{ for all }s\ge0\}.
```

Here $`\eta`$ does not depend on $`\varphi`$. By the theorem of Arzelà and Ascoli $`\mathcal K_c`$ is compact in the maximum norm. Hence $`\{g_\varphi:\varphi\in B'\}`$ is contained in the compact set $`[\text{scalars of modulus}\le R]+\mathcal K_1+\dots+\mathcal K_m`$ of $`BUC(J)`$.

Let $`\varepsilon>0`$. There are $`\varphi_1,\dots,\varphi_r\in B'`$ such that for each $`\varphi\in B'`$ some $`i`$ satisfies $`\|g_\varphi-g_{\varphi_i}\|_\infty\le\varepsilon`$. The points $`(g_{\varphi_1}(t),\dots,g_{\varphi_r}(t))`$, $`t\ge0`$, form a bounded set in a finite-dimensional space. So $`J`$ is a union of finitely many sets on each of which every $`g_{\varphi_i}`$ varies by at most $`\varepsilon`$. If $`t`$ and $`t'`$ are in the same set, then

```math
\|T(t)x-T(t')x\|=\sup_{\varphi\in B'}|g_\varphi(t)-g_\varphi(t')|\le3\varepsilon .
```

So the orbit of $`x`$ is totally bounded. This is the last statement of Theorem 1.

*Step 2: decomposition.* Let $`F`$ be the closed linear span of the orbit of $`x`$. It is invariant under all $`T(t)`$. The set of all $`y\in E`$ with a relatively compact orbit is a closed linear subspace, because the semigroup is bounded, and it contains $`T(t)x`$ for all $`t`$. So every $`y\in F`$ has a relatively compact orbit. By the mean ergodic theorem the limit

```math
P_jy=\lim_{N\to\infty}\frac1N\sum_{k=0}^{N-1}T(kt_j)y\qquad(y\in F)
```

exists, $`P_j`$ is a bounded projection of $`F`$ onto $`F\cap\ker(T(t_j)-I)`$, and it commutes with all $`T(t)`$ and all $`P_i`$. We show by induction on $`n`$ that

```math
(I-P_1)\cdots(I-P_n)y=0\quad\text{if }y\in F\text{ and }(T(t_1)-I)\cdots(T(t_n)-I)y=0 .
```

For $`n=1`$ this is clear. Let $`n\ge2`$ and $`h=(I-P_n)y`$. The vector $`(T(t_1)-I)\cdots(T(t_{n-1})-I)y`$ lies in $`F\cap\ker(T(t_n)-I)`$, so it is fixed by $`P_n`$, and

```math
(T(t_1)-I)\cdots(T(t_{n-1})-I)h=(I-P_n)(T(t_1)-I)\cdots(T(t_{n-1})-I)y=0 .
```

By the induction hypothesis $`(I-P_1)\cdots(I-P_{n-1})h=0`$.

For $`y=x`$ we expand the product. Since the $`P_j`$ commute, $`x=x-\prod_j(I-P_j)x`$ is a sum of vectors in the ranges of $`P_1,\dots,P_n`$. So $`x\in\ker(T(t_1)-I)+\dots+\ker(T(t_n)-I)`$. ∎

## 3. Remarks

1. *One vector is enough.* The proof uses the strong continuity only for the given $`x`$. For a bounded semigroup $`(T(t))_{t\ge0}`$ and every $`x`$ in the left side of (1) with $`\|T(s)x-x\|\to0`$ as $`s\to0`$, $`x`$ is a sum as in (1).
2. *Boundedness is needed.* For $`T(t)=\begin{pmatrix}1&t\\0&1\end{pmatrix}`$ on $`\mathbb R^2`$ and $`t_1,t_2>0`$ the left side of (1) for $`n=2`$ is $`\mathbb R^2`$, and the right side is $`\mathbb R\times\{0\}`$.
3. *Strong continuity is needed.* Let $`T(t)f(x,y)=f(x+t,y)`$ on the space $`BC(\mathbb R^2)`$ of bounded continuous functions. These are isometries, and $`t\mapsto T(t)f`$ is continuous for the topology of uniform convergence on compact sets, but not for the norm. Here (1) fails for $`n=2`$, $`t_1=1`$, $`t_2=\sqrt2`$. Let $`p_k/q_k`$ be convergents of $`\sqrt2`$ with $`q_1\lt q_2\lt\cdots`$, let $`u_k(x)=\cos(2\pi q_kx)`$ and $`v_k(x)=\cos(2\pi p_kx/\sqrt2)`$, and let $`\varphi_k:\mathbb R\to[0,1]`$ be continuous functions with $`\varphi_k(1/k)=1`$ whose supports are pairwise disjoint, do not contain $`0`$ and tend to $`0`$. Since $`|q_k-p_k/\sqrt2|\to0`$, we have $`u_k-v_k\to0`$ uniformly on compact sets. So $`f(x,y)=\sum_k\varphi_k(y)(u_k(x)-v_k(x))`$ is in $`BC(\mathbb R^2)`$, and it is in the left side of (1). Suppose $`f=F_1+F_2`$ with $`F_1\in\ker(T(1)-I)`$ and $`F_2\in\ker(T(\sqrt2)-I)`$. For $`y=1/k`$ the function $`F_1-u_k=-v_k-F_2`$ of $`x`$ is continuous with the periods $`1`$ and $`\sqrt2`$, so it is constant. Hence $`F_1(0,\frac1k)-F_1(\frac1{2q_k},\frac1k)=2`$ for all $`k`$, which contradicts the continuity of $`F_1`$ at $`(0,0)`$. The third part of [FR, Problem 3.33] asks in general what can be said for such weaker topologies. We do not treat it here.

## References

- [F] B. Farkas, A note on the periodic decomposition problem for semigroups, Semigroup Forum 92 (2016), 587–597, https://doi.org/10.1007/s00233-015-9719-z , https://arxiv.org/abs/1401.1226 .
- [FR] B. Farkas and Sz. Gy. Révész, The periodic decomposition problem, in: Theory and Applications of Difference Equations and Discrete Dynamical Systems, Springer 2014, 143–169, https://doi.org/10.1007/978-3-662-44140-4_8 , https://arxiv.org/abs/1312.3798 .
- [KS] V. M. Kadets and S. B. Shumyatskiy, Additions to the periodic decomposition theorem, Acta Math. Hungar. 90 (2001), 293–305.
