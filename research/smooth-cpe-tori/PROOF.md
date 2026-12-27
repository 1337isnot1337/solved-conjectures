# Smooth torus maps with completely positive entropy

## 1. Statement

A **system** is a continuous map $`f:X\to X`$ of a compact metrizable space. A **factor** of $`f`$ is a continuous map $`g:Q\to Q`$ of a compact metrizable space together with a continuous surjection $`q:X\to Q`$ with $`qf=gq`$. It is trivial if $`Q`$ is one point. The map $`f`$ has **completely positive entropy** (CPE) if every non-trivial factor has positive topological entropy. We write $`\mathbb T=\mathbb R/\mathbb Z`$, and $`\mathrm{CPE}^k(\mathbb T^n)`$ for the set of all $`f\in C^k(\mathbb T^n,\mathbb T^n)`$ with completely positive entropy.

**Theorem 1.** Let $`1\le k\le\infty`$.

1. If $`n\ge2`$, then $`\mathrm{CPE}^k(\mathbb T^n)`$ is complete coanalytic. More precisely, let $`C\subset\mathbb T`$ be a Cantor set and $`K(C)`$ the space of nonempty compact subsets of $`C`$. There is a continuous map $`K(C)\to C^\infty(\mathbb T^n,\mathbb T^n)`$, $`A\mapsto f_A`$, such that $`f_A`$ has completely positive entropy if and only if $`A`$ is countable.
2. If $`n=1`$, then $`\mathrm{CPE}^k(\mathbb T)`$ is Borel.

Both statements hold for the $`C^k`$ topology on $`C^k(\mathbb T^n,\mathbb T^n)`$ and for the uniform topology.

**The source questions.** Darji and García-Ramos ([arXiv 2107.09263](https://arxiv.org/abs/2107.09263), Question 6.2) ask for the descriptive complexity of the family of smooth maps with CPE on some manifold, and expect that the answer depends on the topology on the space of smooth maps. García-Ramos asks in the collection of Buzzi et al. ([arXiv 2305.00248](https://arxiv.org/abs/2305.00248), Question 2.2) for the complexity of $`\mathrm{CPE}^k(\mathbb T^n)`$ for $`k\ge1`$ and $`n\ge1`$. Theorem 1 answers the second question for all $`k`$ and $`n`$, and the first one for tori. It does not depend on the topology.

**What was known.** For $`k=0`$ the set is complete coanalytic for every $`n\ge1`$ (Darji and García-Ramos, Section 4 of the same paper). So differentiability changes the answer in dimension one only. They also show (Proposition 2.12) that the set $`\mathrm{CPE}(X)`$ of all continuous maps $`X\to X`$ with CPE is coanalytic in $`C(X,X)`$ for every compact metrizable space $`X`$.

**The two topologies.** The space $`C^k(\mathbb T^n,\mathbb T^n)`$ with the $`C^k`$ topology is Polish, and the inclusion into $`C(\mathbb T^n,\mathbb T^n)`$ with the uniform topology is continuous and injective. By the Lusin–Souslin theorem its image is a Borel set, and the inclusion is a Borel isomorphism onto the image. So the Borel sets, the analytic sets and the coanalytic sets are the same for both topologies, and so is completeness. By the result just quoted, $`\mathrm{CPE}^k(\mathbb T^n)`$ is coanalytic for all $`k`$ and $`n`$. By a theorem of Hurewicz the set of countable elements of $`K(C)`$ is complete coanalytic (Kechris, *Classical Descriptive Set Theory*, Theorem 27.5; leaving out the empty set does not matter). So part 1 follows from the statement on the maps $`f_A`$.

We use the following facts about entropy. A factor of a system of entropy zero has entropy zero. We have $`h(f^N)=N\,h(f)`$, and $`h(f)`$ is the supremum of the entropies of the invariant probability measures.

## 2. The maps in dimension at least two

Let $`n\ge2`$ and $`m=n-1`$. We write points of $`\mathbb T^n`$ as $`(\theta,s)`$ with $`\theta=(\theta_1,\dots,\theta_m)\in\mathbb T^m`$ and $`s\in\mathbb T`$.

**The vector fields.** Let $`I_1,I_2,\dots`$ be a countable base of $`\mathbb T`$ consisting of open arcs with closures different from $`\mathbb T`$. Let $`\rho_i\ge0`$ be a $`C^\infty`$ function on $`\mathbb T`$ with $`\{\rho_i>0\}=I_i`$, and choose $`c_i>0`$ such that all derivatives of $`c_i\rho_i`$ of order at most $`i`$ are bounded by $`2^{-i}`$. For $`A\in K(C)`$ let $`d_i(A)`$ be the distance between $`A`$ and $`\overline{I_i}`$, and let

```math
\beta_A=\sum_{i\ge1}d_i(A)\,c_i\rho_i .
```

The series converges in $`C^\infty(\mathbb T)`$, uniformly in $`A`$. As every $`d_i`$ is continuous on $`K(C)`$, the map $`A\mapsto\beta_A\in C^\infty(\mathbb T)`$ is continuous. If $`s\in A`$ and $`s\in I_i`$, then $`d_i(A)=0`$. So $`\beta_A=0`$ on $`A`$. If $`s\notin A`$, there is an $`i`$ with $`s\in I_i`$ and $`\overline{I_i}\cap A=\emptyset`$. So $`\beta_A>0`$ on $`\mathbb T\setminus A`$.

Let $`\chi^A_t`$, $`t\in\mathbb R`$, be the flow of the vector field $`\beta_A\,\partial_s`$ on $`\mathbb T`$. It fixes the points of $`A`$. The components of $`\mathbb T\setminus A`$ are open arcs $`J`$ with end points in $`A`$ (if $`A`$ is one point, there is one component, and both ends are this point). As $`\beta_A`$ is smooth and vanishes at the ends of $`J`$, the flow needs infinite time to reach them. So for each $`J`$ there is a diffeomorphism $`\tau:J\to\mathbb R`$ with $`\tau(\chi^A_t(s))=\tau(s)+t`$.

**The function $`\psi`$.** Let $`\psi:\mathbb T\to\mathbb R`$ be a $`C^\infty`$ function with $`|\psi|\le1+\sqrt2`$ and

* $`\psi(t)=1`$ for $`|t-\tfrac14|\le\tfrac1{32}`$,
* $`\psi(t)=-1-\sqrt2`$ for $`|t-\tfrac34|\le\tfrac1{32}`$,
* $`\psi(t)=0`$ if $`|t-\tfrac14|\ge\tfrac1{16}`$ and $`|t-\tfrac34|\ge\tfrac1{16}`$.

**Definition.** Let

```math
f_A(\theta,s)=\bigl(2\theta,\ \chi^A_{\psi(\theta_1)}(s)\bigr).
```

This is a $`C^\infty`$ map $`\mathbb T^n\to\mathbb T^n`$, and it depends continuously on $`A`$ in the $`C^\infty`$ topology, because the flow of a vector field depends continuously on the vector field in this topology. On $`\mathbb T^m\times J`$, with the coordinate $`\tau\in\mathbb R`$ in place of $`s`$, it is the map

```math
F(\theta,\tau)=(2\theta,\ \tau+\psi(\theta_1)). \tag{1}
```

## 3. A factor of entropy zero is constant over a gap

For $`N\ge1`$ and $`t\in\mathbb T`$ let $`S_N(t)=\sum_{j=0}^{N-1}\psi(2^jt)`$.

**Lemma 2.** For all $`\delta>0`$ and $`c_0>0`$ there is an $`N`$ with $`2^{-N}\le\delta`$ and the following property. For all $`t^0,t^*\in\mathbb T`$ and all $`c\in[-c_0,c_0]`$ there is a $`t\in\mathbb T`$ with

```math
|t-t^0|\le\delta,\qquad 2^Nt=t^*,\qquad |S_N(t)-c|\le\delta .
```

*Proof.* Let $`\Lambda`$ be a Lipschitz constant of $`\psi`$. Choose $`p\ge1`$ with $`2^{-p}\le\delta`$ and $`q\ge6`$ with $`2^{-q}\Lambda\le\delta/2`$. Let $`c_1=c_0+3p+5`$. The numbers $`x-y\sqrt2`$ with integers $`x,y\ge0`$ are dense in $`\mathbb R`$. By compactness there is an $`x_0`$ such that every $`c'\in[-c_1,c_1]`$ has distance at most $`\delta/2`$ from some $`x-y\sqrt2`$ with $`0\le x,y\le x_0`$. Let $`N=p+q+31x_0+6`$.

We identify $`\mathbb T`$ with $`[0,1)`$ and write numbers with binary digits. Let $`w=\varepsilon_1\cdots\varepsilon_p`$ be the first $`p`$ digits of $`t^0`$, and consider the words

```math
u=0^6\,1\,0^6,\qquad v=0^6\,1^6\,0^6
```

of lengths 13 and 18. For $`0\le x,y\le x_0`$ let $`z=N-p-q-13x-18y\ge6`$ and

```math
t=0.\,w\,0^q\,u^x\,v^y\,0^z+2^{-N}t^* .
```

Then $`2^Nt=t^*`$ in $`\mathbb T`$ and $`|t-t^0|\le2^{-p}\le\delta`$. The number $`t_j=2^jt`$ mod 1 has the digits of $`t`$ from the place $`j+1`$ on. We compute the sum of the $`\psi(t_j)`$ over the parts of the word.

* *The part $`w`$.* For $`0\le j\lt p`$ the number $`t_j`$ differs from $`0.\varepsilon_{j+1}\cdots\varepsilon_p`$ by at most $`2^{-(p-j)-q}`$. So this part of the sum differs from $`\sigma=\sum_{j=0}^{p-1}\psi(0.\varepsilon_{j+1}\cdots\varepsilon_p)`$ by at most $`2^{-q}\Lambda\le\delta/2`$. The number $`\sigma`$ depends on $`t^0`$ only, and $`|\sigma|\le3p`$.
* *The part $`0^q`$.* After it there are at least six more zeros. So $`t_j\le2^{-6}`$ and $`\psi(t_j)=0`$.
* *A word $`u`$.* After it there are at least six zeros. If there are $`i`$ zeros in front of the digit 1, $`0\le i\le6`$, then $`2^{-i-1}\le t_j\le2^{-i-1}+2^{-i-13}`$. For $`i=1`$ we get $`\psi(t_j)=1`$. For $`i=0`$ the number $`t_j`$ is close to $`\tfrac12`$, and for $`i\ge2`$ it is at most $`\tfrac18+2^{-15}`$. So $`\psi(t_j)=0`$ in these cases. After the digit 1 we have $`t_j\le2^{-6}`$ and $`\psi(t_j)=0`$. The sum over a word $`u`$ is 1.
* *A word $`v`$.* After it there are at least six zeros. If there are $`i`$ zeros in front of the six ones, $`0\le i\le6`$, then $`2^{-i}(1-2^{-6})\le t_j\lt2^{-i}`$. For $`i=2`$ we get $`\psi(t_j)=1`$. For $`i=0`$ and $`i=1`$ the number $`t_j`$ is close to 1 and to $`\tfrac12`$, and for $`i\ge3`$ it is less than $`\tfrac18`$. So $`\psi(t_j)=0`$ in these cases. If $`t_j`$ begins with exactly $`l`$ ones, $`1\le l\le5`$, then $`1-2^{-l}\le t_j\le1-2^{-l}+2^{-l-12}`$. For $`l=2`$ we get $`\psi(t_j)=-1-\sqrt2`$. For $`l=1`$ the number $`t_j`$ is close to $`\tfrac12`$, and for $`l\ge3`$ it is at least $`\tfrac78`$. So $`\psi(t_j)=0`$ in these cases. On the last zeros of $`v`$ the value is 0. The sum over a word $`v`$ is $`1-1-\sqrt2=-\sqrt2`$.
* *The part $`0^z`$.* If $`i`$ zeros are left, $`1\le i\le z`$, then $`t_j=2^{-i}t^*`$. For $`i\ge3`$ this is less than $`\tfrac18`$ and $`\psi(t_j)=0`$. So the sum is $`\sigma^*=\psi(t^*/2)+\psi(t^*/4)`$ (here $`t^*\in[0,1)`$). It depends on $`t^*`$ only, and $`|\sigma^*|\le5`$.

Together, $`|S_N(t)-(\sigma+\sigma^*+x-y\sqrt2)|\le\delta/2`$. The number $`c'=c-\sigma-\sigma^*`$ is in $`[-c_1,c_1]`$. We choose $`x`$ and $`y`$ with $`|c'-(x-y\sqrt2)|\le\delta/2`$. $`\square`$

**Proposition 3.** Let $`q:\mathbb T^n\to Q`$ be a factor map from $`f_A`$ to a system $`g`$ of entropy zero, and let $`J`$ be a component of $`\mathbb T\setminus A`$. Then $`q`$ is constant on $`\mathbb T^m\times\overline J`$.

*Proof.* It is enough to show that $`q`$ is constant on $`\mathbb T^m\times J`$. We use the coordinates $`(\theta,\tau)\in\mathbb T^m\times\mathbb R`$ and (1). Suppose that $`q(x_1)\ne q(x_2)`$ for $`x_i=(\theta^i,\tau_i)`$, $`i=1,2`$. Let $`V_1`$ and $`V_2`$ be disjoint closed neighbourhoods of $`q(x_1)`$ and $`q(x_2)`$. There is a $`\delta>0`$ such that $`q(G_i)\subset V_i`$ for

```math
G_i=\{(\theta,\tau):|\theta_l-\theta^i_l|\le\delta\text{ for }1\le l\le m,\ |\tau-\tau_i|\le\delta\}.
```

Let $`N`$ be the number of Lemma 2 for $`\delta`$ and $`c_0=|\tau_1-\tau_2|+\delta`$. We claim that

```math
F^N(G_i)\supset G_j\qquad\text{for all }i,j\in\{1,2\}. \tag{2}
```

Let $`(\theta^*,\tau^*)\in G_j`$. Then $`|\tau^*-\tau_i|\le c_0`$. By Lemma 2 there is a $`\theta_1`$ with $`|\theta_1-\theta^i_1|\le\delta`$, $`2^N\theta_1=\theta^*_1`$ and $`|S_N(\theta_1)-(\tau^*-\tau_i)|\le\delta`$. For $`2\le l\le m`$ the solutions $`\theta_l`$ of $`2^N\theta_l=\theta^*_l`$ are $`2^{-N}`$-dense in $`\mathbb T`$, and $`2^{-N}\le\delta`$. So there is one with $`|\theta_l-\theta^i_l|\le\delta`$. Let $`\tau=\tau^*-S_N(\theta_1)`$. Then $`|\tau-\tau_i|\le\delta`$, so $`(\theta,\tau)\in G_i`$, and $`F^N(\theta,\tau)=(\theta^*,\tau^*)`$. This proves (2).

By (2), for every word $`\omega=\omega_0\cdots\omega_L`$ in the letters 1 and 2 there is a point $`x_\omega\in G_{\omega_0}`$ with $`F^{Nl}(x_\omega)\in G_{\omega_l}`$ for $`0\le l\le L`$. We find it by choosing preimages, starting with a point of $`G_{\omega_L}`$. Then $`g^{Nl}(q(x_\omega))\in V_{\omega_l}`$. For different words these orbits are at some time $`Nl`$ in different sets $`V_1,V_2`$, so they are separated by the distance of $`V_1`$ and $`V_2`$. So $`h(g^N)\ge\log2`$ and $`h(g)>0`$, a contradiction. $`\square`$

**Proposition 4.** The map $`f_A`$ has completely positive entropy if and only if $`A`$ is countable.

*Proof.* Let $`A`$ be countable and let $`q:\mathbb T^n\to Q`$ be a factor map to a system of entropy zero. For every $`s\in\mathbb T\setminus A`$ the map $`q`$ is constant on $`\mathbb T^m\times\{s\}`$ by Proposition 3. As $`A`$ is a countable set, $`\mathbb T\setminus A`$ is dense in $`\mathbb T`$, and by continuity $`q`$ is constant on $`\mathbb T^m\times\{s\}`$ for every $`s\in\mathbb T`$. So $`q(\theta,s)=r(s)`$ with a continuous map $`r:\mathbb T\to Q`$, and $`r`$ is constant on the closure of each component of $`\mathbb T\setminus A`$. These closures contain points of $`A`$. So $`Q=r(\mathbb T)=r(A)`$ is countable. It is also a connected metrizable space, and such a space is uncountable or has only one point. So $`Q`$ is one point.

Let $`A`$ be uncountable. Then $`A`$ contains a Cantor set $`P`$. There is a continuous surjection $`r:\mathbb T\to\mathbb T`$ that is constant on each component of $`\mathbb T\setminus P`$: cut $`\mathbb T`$ at a point outside $`P`$, take a monotone map of the interval onto $`[0,1]`$ that is constant on each component of the complement of $`P`$ (a devil’s staircase), and identify the ends. The flow $`\chi^A`$ fixes the points of $`A`$ and maps each component of $`\mathbb T\setminus A`$ to itself, and each such component lies in a component of $`\mathbb T\setminus P`$. So $`r(\chi^A_t(s))=r(s)`$ for all $`s`$ and $`t`$. So $`(\theta,s)\mapsto r(s)`$ is a factor map from $`f_A`$ to the identity of $`\mathbb T`$. This factor is not trivial and has entropy zero. So $`f_A`$ does not have completely positive entropy. $`\square`$

This proves part 1 of Theorem 1.

## 4. A sufficient condition in dimension one

An **arc** is a closed arc in $`\mathbb T`$ that is not a point and not $`\mathbb T`$. Let $`Y`$ be an arc or $`Y=\mathbb T`$. We say that a continuous map $`h:Y\to Y`$ has property (W) if for every $`r\ge1`$ and all nonempty open subsets $`U_1,\dots,U_r,V_1,\dots,V_r`$ of $`Y`$ there is an $`N\ge1`$ with

```math
h^N(U_i)\cap V_i\ne\emptyset\qquad\text{for }i=1,\dots,r.
```

(This is weak mixing of all orders. On arcs and on the circle it is known to be equivalent to mixing. We do not use this.)

**Lemma 5.** If $`h`$ has property (W), then every factor of $`h`$ of entropy zero is trivial.

*Proof.* Let $`q:Y\to Q`$ be a factor map to $`g`$ with $`h(g)=0`$, and suppose that $`Q`$ has two different points. Let $`V_1`$ and $`V_2`$ be disjoint closed neighbourhoods of them. Choose six pairwise disjoint arcs $`B_1^a\subset q^{-1}(V_1)`$ and $`B_2^a\subset q^{-1}(V_2)`$, $`a=1,2,3`$, in the interior of $`Y`$. This is possible, because $`q^{-1}(V_i)`$ contains a nonempty open set. The complement of the six arcs in $`Y`$ has six components if $`Y=\mathbb T`$ and seven if $`Y`$ is an arc. All of them are open in $`Y`$ and nonempty. By (W) there is an $`N`$ such that $`h^N(B)`$ meets each of these components, for each of the six arcs $`B`$.

The set $`I=h^N(B)`$ is connected. If $`Y`$ is an arc, $`I`$ meets the first and the last component and so contains all six arcs. If $`Y=\mathbb T`$, the complement of $`I`$ is connected or empty. If it met two of the six arcs, it would contain one of the two open arcs between them, and so a whole component of the complement. But $`I`$ meets every component. So in both cases $`h^N(B)`$ contains at least five of the six arcs.

So for each of the six arcs $`B`$ and each $`i\in\{1,2\}`$ there is an $`a`$ with $`h^N(B)\supset B_i^a`$. As in the proof of Proposition 3, for every word $`\omega_0\cdots\omega_L`$ there is a point $`x`$ with $`h^{Nl}(x)\in q^{-1}(V_{\omega_l})`$ for $`0\le l\le L`$, and $`h(g)>0`$, a contradiction. $`\square`$

**Lemma 6.** Let $`h:Y\to Y`$ be continuous such that all powers $`h^j`$, $`j\ge1`$, are transitive and the periodic points are dense in $`Y`$. Then $`h`$ has property (W).

Here $`h`$ is **transitive** if for all nonempty open $`U,V\subset Y`$ there is a $`j\ge0`$ with $`h^j(U)\cap V\ne\emptyset`$.

*Proof.* By induction on $`r`$ we find $`N\ge1`$ and periodic points $`p_i\in U_i`$ with $`h^N(p_i)\in V_i`$ for $`i\le r`$. As the periodic points are dense, $`h`$ is surjective. For $`r=0`$ take $`N=1`$. Suppose that this holds for $`r-1`$ with the number $`N'`$, and let $`\ell`$ be a common period of $`p_1,\dots,p_{r-1}`$. The set $`h^{-N'}(V_r)`$ is open and nonempty. As $`h^\ell`$ is transitive, there is a $`j\ge0`$ with $`h^{\ell j}(U_r)\cap h^{-N'}(V_r)\ne\emptyset`$. Let $`N=N'+\ell j`$. Then the open set $`U_r\cap h^{-N}(V_r)`$ is not empty, and it contains a periodic point $`p_r`$. For $`i\lt r`$ we have $`h^N(p_i)=h^{N'}(p_i)\in V_i`$. $`\square`$

**Lemma 7.** Let $`f:\mathbb T\to\mathbb T`$ be continuous and $`N\ge1`$. Suppose that either $`f^N`$ has property (W) on $`\mathbb T`$, or there are finitely many arcs $`J_1,\dots,J_r`$ with $`\bigcup J_i=\mathbb T`$ such that $`f^N(J_i)=J_i`$ and $`f^N|J_i`$ has property (W) for all $`i`$. Then $`f`$ has completely positive entropy.

*Proof.* Let $`q`$ be a factor map from $`f`$ to $`g`$ with $`h(g)=0`$. Then $`h(g^N)=0`$. In the first case $`q`$ is constant by Lemma 5. In the second case Lemma 5 for $`f^N|J_i`$ and the restriction of $`g^N`$ to $`q(J_i)`$ shows that $`q`$ is constant on each $`J_i`$. So $`q(\mathbb T)`$ is finite and connected, and it is one point. $`\square`$

## 5. The condition is necessary for differentiable maps

**Proposition 8.** Let $`f:\mathbb T\to\mathbb T`$ be a $`C^1`$ map with completely positive entropy. Then the assumption of Lemma 7 holds for some $`N`$.

We prove this in several steps. Let $`f`$ be as in the proposition.

**Step 1. Powers.** *Every power $`f^N`$ has completely positive entropy.* Let $`q:\mathbb T\to Q`$ be a factor map from $`f^N`$ to a system $`g`$ of entropy zero. The map $`x\mapsto(q(x),q(fx),\dots,q(f^{N-1}x))`$ is a factor map from $`f`$ onto a subsystem of $`(y_0,\dots,y_{N-1})\mapsto(y_1,\dots,y_{N-1},g(y_0))`$ on $`Q^N`$. The $`N`$-th power of the last map is $`g\times\dots\times g`$, which has entropy zero. So the factor is trivial, and $`q`$ is constant.

**Step 2. Periodic points.** *The set $`\mathrm{Per}(f)`$ of periodic points is dense in $`\mathbb T`$.* If $`f`$ has no periodic points, then an irrational rotation is a factor of $`f`$ (Auslander and Katznelson, *Continuous maps of the circle without periodic points*, Israel J. Math. 32, 1979), which is not possible. So $`f`$ has periodic points. Let $`S`$ be the closure of the union of the supports of all $`f`$-invariant probability measures. Then $`f(S)\subset S`$. If $`S\ne\mathbb T`$, then collapsing $`S`$ to a point gives a non-trivial factor. An ergodic measure of this factor that is not the point mass at the point $`S`$ would come from an $`f`$-invariant probability measure on $`\mathbb T\setminus S`$, because the factor map is injective there. So the point mass is the only invariant probability measure, and the factor has entropy zero, a contradiction. So $`S=\mathbb T`$. By the recurrence theorem of Poincaré the recurrent points of $`f`$ are dense in $`\mathbb T`$. The closure of the recurrent points is the centre of $`f`$, and for a circle map with periodic points the centre is the closure of the periodic points (Coven and Mulvey, *Transitivity and the centre for maps of the circle*, Ergodic Theory Dynam. Systems 6, 1986).

A power of $`f`$ has the same periodic points. We will use the following facts. Let $`P=\mathrm{Per}(f)`$ and $`g=f^N`$.

> (a) The map $`f`$ is injective on $`P`$ and $`f(P)=P`$. If $`p,p'\in P`$ and $`f(p)=f(p')`$, then $`p`$ and $`p'`$ are both on the cycle of $`f(p)`$, and $`f`$ is injective on it.
>
> (b) If $`E`$ is a closed set with $`g(E)\subset E`$, and $`p\in P`$ has $`g(p)\in E`$, then $`p\in E`$. Indeed $`p=g^\ell(p)=g^{\ell-1}(g(p))`$ for some $`\ell\ge1`$. If also $`P\cap E`$ is dense in $`E`$, then $`g(E)=E`$: every $`p\in P\cap E`$ is the image of $`g^{\ell-1}(p)\in E`$, so the closed set $`g(E)`$ contains $`P\cap E`$.
>
> (c) If $`E`$ is an arc, then $`f^j(E)`$ is not a point for any $`j`$, because $`E`$ contains infinitely many points of $`P`$.

**Step 3. Orbits of open arcs.** *Let $`Y`$ be an arc with $`g(Y)=Y`$, or $`Y=\mathbb T`$. Let $`U`$ be a nonempty open subset of $`Y`$ such that $`W=\overline{\bigcup_{j\ge0}g^j(U)}`$ is not $`Y`$. Then $`Y`$ is a finite union of arcs with pairwise disjoint interiors, at least two, and there is an $`\ell\ge1`$ such that $`g^\ell`$ maps each of them onto itself.*

We may assume that $`U`$ is connected, because we can make $`U`$ smaller. Let $`p\in U`$ be periodic, $`g^e(p)=p`$. For $`0\le i\lt e`$ the sets $`g^{ej+i}(U)`$, $`j\ge0`$, are connected and contain $`g^i(p)`$. So their union is connected, and $`W`$ is a union of $`e`$ closed connected sets, which are arcs by (c). So $`W`$ is a finite union of pairwise disjoint arcs. The set $`Y\setminus W`$ is open in $`Y`$, not empty and has finitely many components. So $`W'=\overline{Y\setminus W}`$ is a finite union of pairwise disjoint arcs too. The components of $`W`$ and of $`W'`$ have pairwise disjoint interiors, and their union is $`Y`$.

We have $`g(W)\subset W`$, and $`P\cap W`$ is dense in $`W`$. By (b) $`g(W)=W`$, and $`g(P\cap Y\setminus W)\subset Y\setminus W`$. By density $`g(W')\subset W'`$ and so $`g(W')=W'`$. The map $`g`$ maps each component of $`W`$ into a component of $`W`$. As $`g(W)=W`$, this gives a surjective map, so a permutation, of the finite set of components, and each component is mapped onto a component. The same holds for $`W'`$. So a power $`g^\ell`$ maps every component of $`W`$ and of $`W'`$ onto itself.

**Step 4. The first division.** If all powers of $`f`$ are transitive, then $`f`$ has property (W) by Step 2 and Lemma 6, and we are done with $`N=1`$. Otherwise there is a $`j`$ such that $`f^j`$ is not transitive, and there is a nonempty open $`U\subset\mathbb T`$ whose orbit under $`f^j`$ is not dense. By Step 3 there are finitely many arcs $`K_1,\dots,K_r`$ with pairwise disjoint interiors and union $`\mathbb T`$, and a power $`g`$ of $`f`$ with $`g(K_i)=K_i`$ for all $`i`$. We fix them. Let $`K=[a,b]`$ be one of these arcs. We use the notation of intervals for $`K`$.

**Step 5. The second power is enough.** *Let $`a\lt d\lt b`$ and $`n\ge1`$ with $`g^n([a,d])=[a,d]`$ and $`g^n([d,b])=[d,b]`$. Then $`g^2([a,d])=[a,d]`$ and $`g^2([d,b])=[d,b]`$.*

For $`i\in\mathbb Z/n`$ let $`L_i=g^i([a,d])`$ and $`R_i=g^i([d,b])`$, with $`0\le i\lt n`$. These are arcs by (c), $`L_i\cup R_i=K`$, $`g(L_i)=L_{i+1}`$ and $`g(R_i)=R_{i+1}`$. If $`p\in P\cap K`$, then

```math
p\in L_i\iff g(p)\in L_{i+1},\qquad p\in R_i\iff g(p)\in R_{i+1}. \tag{3}
```

One direction is clear. If $`g(p)\in L_{i+1}`$ and $`g^\ell(p)=p`$, then $`p=g^{n\ell-1}(g(p))\in L_{i+n\ell}=L_i`$.

If $`L_i\cap R_i`$ were an arc, it would contain infinitely many points of $`P`$. By (3) and (a), applied $`n-i`$ times, $`L_0\cap R_0`$ would contain infinitely many points. But $`L_0\cap R_0=\{d\}`$. As $`L_i\cup R_i=K`$, the set $`L_i\cap R_i`$ is not empty. So it is one point $`d_i`$, and $`L_i`$ and $`R_i`$ are the two arcs into which $`d_i`$ divides $`K`$. We have $`g(d_i)=d_{i+1}`$. The set $`\Delta=\{d_i:i\in\mathbb Z/n\}`$ divides $`K`$ into finitely many arcs $`M`$. Two points of $`K\setminus\Delta`$ are in the interior of the same arc $`M`$ if and only if they are in the same one of the sets $`L_i,R_i`$ for every $`i`$. By (3) and (a), $`g`$ maps the points of $`P\setminus\Delta`$ in one arc $`M`$ to points of $`P\setminus\Delta`$ in one arc $`M'`$. (If $`g(p)\in\Delta`$, then $`p\in\Delta`$, because $`g(\Delta)=\Delta`$ and $`\Delta`$ consists of periodic points.) So $`g(M)\subset M'`$. As $`g(K)=K`$, the map $`M\mapsto M'`$ is surjective, so it is a permutation, and $`g(M)=M'`$ (the arc $`M'`$ is the only one of the images $`g(M'')`$ that contains interior points of $`M'`$, and $`g(M)`$ is closed). If $`M_1`$ and $`M_2`$ have a common point, then so do $`M_1'`$ and $`M_2'`$. So the permutation preserves neighbours in the finite linear order of the arcs, and it is the identity or reverses the order. So $`g^2`$ maps every arc $`M`$ onto itself. As $`d=d_0\in\Delta`$, the arcs $`[a,d]`$ and $`[d,b]`$ are unions of arcs $`M`$. This proves the claim.

**Step 6. The set of division points.** Let $`\varphi=g^2`$ and

```math
D=\{d\in(a,b):\varphi([a,d])=[a,d],\ \varphi([d,b])=[d,b]\}.
```

If $`d\in D`$, then $`\varphi(d)\in[a,d]\cap[d,b]`$, so $`\varphi(d)=d`$. By continuity the conditions in the definition of $`D`$ are preserved under limits in $`(a,b)`$. So $`D\cup\{a,b\}`$ is closed. By a **gap** we mean a component $`(u,v)`$ of $`[a,b]\setminus(D\cup\{a,b\})`$. For a gap, $`[u,v]=[a,v]\cap[u,b]`$, so $`\varphi([u,v])\subset[u,v]`$, and by (b)

```math
\varphi([u,v])=[u,v]. \tag{4}
```

*The map $`\varphi`$ is not injective on $`[u,v]`$.* Otherwise $`\varphi^2`$ is an increasing homeomorphism of $`[u,v]`$ with a dense set of periodic points. So it is the identity on $`[u,v]`$. Let $`u\lt d\lt v`$. We have $`\varphi^2([a,u])=[a,u]`$ if $`u\ne a`$, and $`\varphi^2([v,b])=[v,b]`$ if $`v\ne b`$. So $`g^4=\varphi^2`$ maps $`[a,d]`$ and $`[d,b]`$ onto themselves. By Step 5 $`d\in D`$, a contradiction.

**Step 7. The set $`D`$ is finite.** The map $`\varphi`$ is $`C^1`$. Let $`(u,v)`$ be a gap. As $`[u,v]`$ is not the circle, we can treat $`\varphi:[u,v]\to[u,v]`$ as a real function. By Step 6 there are two different points in $`[u,v]`$ with the same image, so $`\varphi'`$ has a zero in $`[u,v]`$. By (4) there are points $`x,y\in[u,v]`$ with $`\varphi(x)=u`$ and $`\varphi(y)=v`$, so $`|\varphi'|\ge1`$ at some point of $`[u,v]`$. If there were infinitely many gaps, their lengths would tend to 0, and this would contradict the uniform continuity of $`\varphi'`$. So there are only finitely many gaps.

Suppose that $`D`$ is infinite. As $`D\cup\{a,b\}`$ is closed and its complement in $`[a,b]`$ has finitely many components, it contains an arc $`I`$, and $`\varphi`$ is the identity on $`I`$. A point of $`P`$ outside $`I`$ is not mapped into $`I`$: if $`p\in P`$ and $`p'=\varphi(p)\in I`$, then $`p'`$ is a fixed point of $`\varphi`$, and $`p=p'`$ by (b) with $`E=\{p'\}`$. Let $`Z`$ be the complement of the interior of $`I`$ in $`\mathbb T`$. As $`P`$ is dense, $`\varphi(Z)\subset Z`$. So we can collapse $`Z`$ to a point, and we get a factor of $`\varphi`$ on a circle, which is the identity. This is a non-trivial factor of entropy zero of a power of $`f`$, and it contradicts Step 1. So $`D`$ is finite.

**Step 8. End of the proof.** The finite set $`D`$ divides $`K`$ into the closures $`[u,v]`$ of the gaps, and (4) holds. We claim that all powers of $`\varphi|[u,v]`$ are transitive. Suppose that $`\varphi^j|[u,v]`$ is not transitive. By Step 3 for the arc $`Y=[u,v]`$ and the map $`\varphi^j`$, there are a point $`d\in(u,v)`$ and an $`\ell\ge1`$ such that $`\varphi^{j\ell}`$ maps $`[u,d]`$ and $`[d,v]`$ onto themselves. As $`\varphi`$ maps $`[a,u]`$ (if $`u\ne a`$) and $`[v,b]`$ (if $`v\ne b`$) onto themselves, $`g^{2j\ell}`$ maps $`[a,d]`$ and $`[d,b]`$ onto themselves. By Step 5 $`d\in D`$, a contradiction.

So by Lemma 6 $`\varphi|[u,v]`$ has property (W). The map $`\varphi=g^2`$ is the same power of $`f`$ for each of the arcs $`K_1,\dots,K_r`$. So the assumption of Lemma 7 holds for this power and the finitely many arcs $`[u,v]`$ in all $`K_i`$. This proves Proposition 8. $`\square`$

## 6. The set is Borel in dimension one

Let $`1\le k\le\infty`$. By Lemma 7 and Proposition 8, a map $`f\in C^k(\mathbb T,\mathbb T)`$ has completely positive entropy if and only if the assumption of Lemma 7 holds for some $`N`$. We show that this condition defines an analytic set.

The set $`\mathcal J`$ of all arcs is a Polish space (an arc is given by its first point and its length in $`(0,1)`$). Fix $`N`$ and $`r`$, and consider the set of all $`(f,J_1,\dots,J_r)\in C^k(\mathbb T,\mathbb T)\times\mathcal J^r`$ with

* $`\bigcup J_i=\mathbb T`$ and $`f^N(J_i)=J_i`$ for all $`i`$. This is a closed condition.
* $`f^N|J_i`$ has property (W) for all $`i`$. It is enough to test (W) for open sets from a countable base of $`\mathbb T`$ consisting of open arcs, in the following form: if $`U_1,\dots,U_l,V_1,\dots,V_l`$ are in the base and contained in the interior of $`J_i`$, then there is an $`M\ge1`$ with $`f^{NM}(U_e)\cap V_e\ne\emptyset`$ for $`e\le l`$. This is a countable intersection of Borel conditions on $`(f,J_i)`$.

So this set is Borel, and its projection to $`C^k(\mathbb T,\mathbb T)`$ is analytic. The set of all $`f`$ such that $`f^N`$ has property (W) on $`\mathbb T`$ is Borel in the same way. The union over all $`N`$ and $`r`$ is $`\mathrm{CPE}^k(\mathbb T)`$. So this set is analytic. It is also coanalytic (Section 1). By the theorem of Souslin it is Borel. This proves part 2 of Theorem 1. $`\square`$

## 7. Remarks

1. The maps $`f_A`$ are not invertible. The theorem is about all $`C^k`$ maps, as in the source questions. We make no statement about diffeomorphisms.

2. The maps $`f_A`$ are not transitive if $`A`$ has at least two points. The question whether the set of mixing maps with completely positive entropy on $`\mathbb T^n`$, $`n\ge2`$, is Borel (García-Ramos and Li, [arXiv 2401.10012](https://arxiv.org/abs/2401.10012), Question 5.21) is a different one, and we do not treat it.

3. For $`k=0`$ and $`n=1`$ the proof of Proposition 8 breaks down in Step 7 only: a continuous map can have infinitely many gaps. This is the source of the high complexity in the theorem of Darji and García-Ramos.
