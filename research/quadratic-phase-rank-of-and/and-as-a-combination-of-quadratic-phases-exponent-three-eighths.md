# The AND function as a combination of $`2^{3n/8+O(1)}`$ quadratic phases

**Status (2026-12-13).** This is a precise partial result. It is not a resolution of the Constant Degree Hypothesis, and it does not contradict that hypothesis: every bound here is still exponential. The proofs were written by AI models. An earlier write-up in Polish was reviewed by separate AI instances. This English text was then reviewed once by another independent AI instance, which found no mathematical errors. No human mathematician has read the proofs. The explicit identities in [`data/`](data/) are checked at every point by two independent programs. There is no Lean formalization and no priority claim. The literature search was bounded and missed the most relevant area (Section 8).

## 1. Statement

A *quadratic phase* on $`\mathbb F_2^n`$ is a function $`\varphi_P(x)=(-1)^{P(x)}`$, where $`P\in\mathbb F_2[x_1,\dots,x_n]`$ has degree at most 2. Let $`\delta_0`$ be the indicator of the point $`0`$. For a ring $`K`$ in which 2 is invertible define

```math
\tau_K(n)=\min\Bigl\{s:\ \delta_0=\sum_{i=1}^{s}a_i\,\varphi_{P_i}\ \text{on } \mathbb F_2^n,\ a_i\in K,\ \deg P_i\le 2\Bigr\},
```

and write $`\tau=\tau_{\mathbb Z[1/2]}`$ and $`\tau_q=\tau_{\mathbb F_q}`$ for odd primes $`q`$. Reduction modulo $`q`$ gives $`\tau_q(n)\le\tau(n)`$. Since $`\mathrm{AND}_n(x)=\delta_0(x+1^n)`$ and the substitution preserves degree, $`\tau(n)`$ is also the least number of quadratic phases whose linear combination is $`\mathrm{AND}_n`$. Identities with coefficients in $`\mathbb Z[1/2]`$ hold over every ring in which 2 is invertible, in particular over $`\mathbb R`$, $`\mathbb C`$ and $`\mathbb F_q`$.

The natural construction (Lemma 2) gives $`\tau(n)\le 2^{\lceil n/2\rceil}`$. We found no better upper bound in the literature, but see the caveat in Section 8.

**Theorem A.** For every $`j\ge 1`$, $`\tau(8j)\le 3\cdot 2^{3j}`$. Consequently $`\tau(n)\le3\cdot2^{3\lceil n/8\rceil}=2^{3n/8+O(1)}`$ for all $`n`$, and

```math
\theta:=\lim_{n\to\infty}\frac{\log_2\tau(n)}{n}\le\frac38 .
```

The limit exists by Lemma 1 and Fekete's lemma. Theorem A improves on the block construction for $`j\ge2`$; for $`j=1`$ it gives 19, against $`\tau(8)\le16`$ from Lemma 2.

**Corollary B (circuits).** Let $`q`$ be an odd prime. For every $`n`$, the function $`\mathrm{AND}_n`$ is computed by an $`\mathrm{AND}_2\circ\mathrm{MOD}_2\circ\mathrm{MOD}_q`$ circuit with at most $`(q-1)\bigl(\tau(\lceil n/(q-1)\rceil)-1\bigr)`$ gates $`\mathrm{MOD}_2`$ and $`O(n^2)`$ gates $`\mathrm{AND}`$. By Theorem A the number of $`\mathrm{MOD}_2`$ gates is at most $`2^{3n/(8(q-1))+o(n)}`$. For $`q=3`$ this is at most $`2^{0.1875\,n+o(n)}`$, against $`2^{n/4}`$ from the block construction.

The Constant Degree Hypothesis of Barrington, Straubing and Thérien asserts that such circuits need size $`2^{\Omega(n)}`$. Corollary B is consistent with it and only lowers the constant in the exponent. Section 5 shows that for $`(d,p)=(2,2)`$ and prime $`q`$ the hypothesis is equivalent to $`\theta_q>0`$, where $`\theta_q=\lim_n\log_2\tau_q(n)/n`$; Theorem A gives $`\theta_q\le\theta\le3/8`$. The exponential lower bound, that is $`\theta_q>0`$, remains open; nothing in this note bears on it.

## 2. Elementary lemmas

Lemmas 1–4 hold for $`\tau_K`$ with any ring $`K`$ in which 2 is invertible; they are stated for $`\tau`$.

**Lemma 1 (products and restriction).** $`\tau(n_1+n_2)\le\tau(n_1)\tau(n_2)`$ and $`\tau(n)\le\tau(n+1)`$.

*Proof.* $`\delta_0(x,x')=\delta_0(x)\delta_0(x')`$ and $`\varphi_P(x)\varphi_{P'}(x')=\varphi_{P+P'}(x,x')`$. Setting $`x_{n+1}=0`$ maps phases to phases. ∎

**Lemma 2 (block construction).** $`\tau(2k)\le 2^k`$.

*Proof.* On two variables, $`\delta_0=\tfrac12\bigl(1+(-1)^{x_1x_2+x_1+x_2}\bigr)`$. Apply Lemma 1. ∎

**Lemma 3 (shift).** An identity $`\delta_0=\sum_{i=1}^{s}a_i\varphi_{P_i}`$ can be rewritten with the same number of phases so that one phase is the constant 1.

*Proof.* Multiply by $`\varphi_{P_1}`$. The left side becomes $`\varphi_{P_1}(0)\,\delta_0=\pm\delta_0`$, and the phases become $`\varphi_{P_i+P_1}`$, the first of which is constant. ∎

**Fourier dictionary.** Fix a basis of the $`\mathbb F_2`$-vector space under consideration and let $`\langle\cdot,\cdot\rangle`$ be the dot product in it. For $`f:\mathbb F_2^n\to\mathbb Q`$ put $`\hat f(u)=\sum_v f(v)(-1)^{\langle u,v\rangle}`$. The map $`f\mapsto\hat f`$ is linear and injective. For a polynomial $`g`$ of degree at most 2 write $`B_g(v,w)=g(v+w)+g(v)+g(w)+g(0)`$. Call $`g`$ *nondegenerate* if the symmetric bilinear form $`B_g`$ is nondegenerate.

**Lemma 4.**
1. $`\hat 1=2^n\delta_0`$.
2. If $`g`$ is nondegenerate, then $`\widehat{(-1)^g}=W_g\cdot(-1)^{g^*}`$ for a constant $`W_g`$ and a polynomial $`g^*`$ of degree at most 2.
3. Let $`F=p+F_0`$ be an affine subspace of dimension $`m`$. Then $`\widehat{1_F}`$ is a combination of at most $`\tau(m)`$ quadratic phases, one of which is the linear phase $`(-1)^{\langle u,p\rangle}`$.

*Proof.* (1) Orthogonality of characters.

(2) Since $`B_g`$ is nondegenerate, there is a linear map $`\kappa`$ with $`\langle u,v\rangle=B_g(\kappa u,v)`$. From $`g(v+w)=g(v)+g(w)+B_g(v,w)+g(0)`$ we get $`g(v)+\langle u,v\rangle=g(v+\kappa u)+g(\kappa u)+g(0)`$. Summing over $`v`$ gives $`\widehat{(-1)^g}(u)=W_g(-1)^{g(\kappa u)+g(0)}`$ with $`W_g=\sum_v(-1)^{g(v)}`$, and $`u\mapsto g(\kappa u)`$ has degree at most 2.

(3) Let $`b_1,\dots,b_m`$ be a basis of $`F_0`$ and $`\pi(u)=(\langle u,b_k\rangle)_{k\le m}\in\mathbb F_2^m`$. Then $`\widehat{1_F}(u)=2^m(-1)^{\langle u,p\rangle}\delta_0(\pi(u))`$. Take an identity for $`\delta_0`$ on $`\mathbb F_2^m`$ with $`\tau(m)`$ phases, one of them constant (Lemma 3). Substituting $`\pi(u)`$ and multiplying by $`(-1)^{\langle u,p\rangle}`$ gives phases of degree at most 2, and the constant phase becomes $`(-1)^{\langle u,p\rangle}`$. ∎

**Consequence.** Suppose $`1=\sum_k c_k f_k`$ on $`\mathbb F_2^n`$. Applying the transform gives $`2^n\delta_0=\sum_k c_k\hat f_k`$. Hence $`\tau(n)`$ is at most the number of *distinct* phases that occur in the expansions of the $`\hat f_k`$ given by Lemma 4. A phase shared by several terms is counted once.

## 3. The pencil and its zero set

Fix $`e\ge 2`$ and $`j\ge1`$. Let $`\mathbb F=\mathbb F_{2^e}`$, $`\mathrm{Tr}=\mathrm{Tr}_{\mathbb F/\mathbb F_2}`$, $`Z=\mathbb F_2^{2j}`$ and $`V=\mathbb F\times\mathbb F\times Z`$, so $`\dim_{\mathbb F_2}V=n=2e+2j`$. Use on $`V`$ an $`\mathbb F_2`$-basis adapted to this decomposition, so that $`\langle(u_1,u_2,w),(0,0,z)\rangle=\langle w,z\rangle`$. Choose $`\mathbb F_2`$-linear maps $`\rho,\sigma:Z\to\mathbb F`$ such that the quadratic form $`t(z)=\mathrm{Tr}(\rho(z)\sigma(z))`$ is nondegenerate on $`Z`$, and let $`Z_0=\{z\in Z:t(z)=0\}`$. Put

```math
G(x,y,z)=xy+\sigma(z)\,x^2+\rho(z)\,y^2\in\mathbb F,\qquad g_c=\mathrm{Tr}(c\,G)\quad(c\in\mathbb F),\qquad D=\{G=0\}.
```

**Lemma 5 (pencil).**
1. Every $`g_c`$ is a polynomial of degree at most 2 over $`\mathbb F_2`$.
2. For $`c\ne0`$, $`g_c`$ is nondegenerate on $`V`$.
3. $`1=2^e\,1_D-\sum_{c\ne0}(-1)^{g_c}`$ on $`V`$.

*Proof.* (1) $`\mathrm{Tr}(cxy)`$ is $`\mathbb F_2`$-bilinear in $`(x,y)`$. Squaring is $`\mathbb F_2`$-linear, so $`(z,x)\mapsto\mathrm{Tr}(c\sigma(z)x^2)`$ is $`\mathbb F_2`$-bilinear, hence a polynomial of degree at most 2. The same holds for $`\mathrm{Tr}(c\rho(z)y^2)`$.

(2) Let $`\alpha=(c\sigma(z))^{1/2}`$ and $`\gamma=(c\rho(z))^{1/2}`$. Both are $`\mathbb F_2`$-linear in $`z`$. Since $`\mathrm{Tr}(w^2)=\mathrm{Tr}(w)`$, we have $`\mathrm{Tr}(c\sigma x^2)=\mathrm{Tr}(\alpha x)`$ and $`\mathrm{Tr}(c\rho y^2)=\mathrm{Tr}(\gamma y)`$. Hence

```math
g_c=\mathrm{Tr}\bigl(c(x+\gamma/c)(y+\alpha/c)\bigr)+\mathrm{Tr}(\alpha\gamma/c),
```

and $`\alpha\gamma/c=(\rho\sigma)^{1/2}`$, so the last term equals $`t(z)`$. The substitution $`x'=x+\gamma/c`$, $`y'=y+\alpha/c`$ is linear and invertible. It shows that $`g_c`$ is equivalent to $`\mathrm{Tr}(cx'y')+t(z)`$, an orthogonal sum of two nondegenerate forms.

(3) By orthogonality of the characters of $`\mathbb F`$, $`\sum_{c\in\mathbb F}(-1)^{\mathrm{Tr}(cG(v))}=2^e\,1_D(v)`$. ∎

By (2), $`G:V\to\mathbb F`$ is a quadratic vectorial bent function: every nonzero component $`g_c`$ is a nondegenerate quadratic form. Its zero set is described by slopes. For $`\lambda\in\mathbb F`$ let

```math
A_\lambda=\{z\in Z:\ \sigma(z)+\lambda^2\rho(z)=\lambda\},\qquad A_\infty=\ker\rho,
```

```math
F_\lambda=\{(x,\lambda x,z):\ x\in\mathbb F,\ z\in A_\lambda\},\qquad F_\infty=\{(0,y,z):\ y\in\mathbb F,\ z\in A_\infty\},\qquad Z'=\{(0,0,z):\ z\in Z\}.
```

For fixed $`\lambda`$ the condition defining $`A_\lambda`$ is $`\mathbb F_2`$-affine in $`z`$. So each $`A_\lambda`$ is empty or an affine subspace of $`Z`$ of some dimension $`a_\lambda`$, and then the *patch* $`F_\lambda`$ is an affine subspace of $`V`$ of dimension $`e+a_\lambda`$ that contains $`(0,0,z)`$ for every $`z\in A_\lambda`$.

**Lemma 6 (slopes).** $`1_D=\sum_{\lambda\in\mathbb F\cup\{\infty\}}1_{F_\lambda}-(-1)^{t(z)}\,1_{Z'}`$. Moreover, a point $`z\in Z`$ lies in exactly two sets $`A_\lambda`$ if $`z\in Z_0`$ and in none otherwise; in particular $`\sum_\lambda|A_\lambda|=2|Z_0|`$.

*Proof.* First, $`F_\lambda\subseteq D`$: $`G(x,\lambda x,z)=x^2(\lambda+\sigma(z)+\lambda^2\rho(z))=0`$ for $`z\in A_\lambda`$, and $`G(0,y,z)=\rho(z)y^2=0`$ for $`z\in\ker\rho`$.

Let $`(x,y,z)\in D`$. If $`x\ne0`$, it lies in $`F_\lambda`$ exactly for $`\lambda=y/x`$. If $`x=0`$ and $`y\ne0`$, then $`\rho(z)=0`$, and it lies only in $`F_\infty`$. Finally, $`(0,0,z)`$ lies in $`D`$, and it lies in $`F_\lambda`$ if and only if $`z\in A_\lambda`$.

If $`\rho(z)\ne0`$, the finite slopes with $`z\in A_\lambda`$ are the roots of $`\rho\lambda^2+\lambda+\sigma=0`$. The substitution $`\lambda=\mu/\rho`$ turns this into $`\mu^2+\mu+\rho\sigma=0`$, which has two roots if $`\mathrm{Tr}(\rho\sigma)=0`$ and none otherwise. If $`\rho(z)=0`$, the slopes are $`\lambda=\sigma(z)`$ and $`\lambda=\infty`$, and $`t(z)=0`$. So $`(0,0,z)`$ lies in two patches if $`t(z)=0`$ and in none if $`t(z)=1`$. Subtracting $`1_D=1`$ at these points leaves $`2-1=1=(-1)^0`$ or $`0-1=-1=(-1)^1`$. ∎

**Theorem 7 (gluing).** Assign to every nonempty $`A_\lambda`$ a point $`z_\lambda\in A_\lambda`$, and let $`b`$ be the number of distinct assigned points. Then

```math
\tau(2e+2j)\le 2^e+\sum_{\lambda:\,A_\lambda\ne\emptyset}\bigl(\tau(e+a_\lambda)-1\bigr)+b .
```

*Proof.* Combine Lemma 5(3) and Lemma 6:

```math
1=2^e\sum_\lambda 1_{F_\lambda}-2^e(-1)^{t(z)}1_{Z'}-\sum_{c\ne0}(-1)^{g_c}.
```

Apply the transform and count phases using Lemma 4 and the Consequence above:
- The $`2^e-1`$ nondegenerate phases $`(-1)^{g_c}`$, $`c\ne0`$, give $`2^e-1`$ phases (Lemma 4(2)).
- The term $`(-1)^{t(z)}1_{Z'}`$ transforms to $`u=(u_1,u_2,w)\mapsto\sum_z(-1)^{t(z)+\langle w,z\rangle}`$. Since $`t`$ is nondegenerate on $`Z`$, this is one quadratic phase in $`w`$ times a constant (Lemma 4(2) on $`Z`$).
- The patch $`F_\lambda=(0,0,z_\lambda)+F_\lambda^0`$ gives at most $`\tau(e+a_\lambda)`$ phases, one of which is the linear phase $`(-1)^{\langle u,(0,0,z_\lambda)\rangle}`$ (Lemma 4(3)). Patches with the same assigned point share this linear phase.

The total is at most $`(2^e-1)+1+\sum_\lambda(\tau(e+a_\lambda)-1)+b`$. ∎

## 4. The subfield family and the proof of Theorem A

**Corollary 8.** Suppose $`j\mid e`$ and $`e/j`$ is odd. Then

```math
\tau(2e+2j)\le 2^e+(2^j+1)\bigl(\tau(e+j)-1\bigr)+2^{j-1}+1 .
```

*Proof.* Let $`\mathbb E=\mathbb F_{2^j}\subseteq\mathbb F`$. Identify $`Z=\mathbb E^2`$ and put $`\rho(a,a')=a`$ and $`\sigma(a,a')=a'`$.

Then $`t(a,a')=\mathrm{Tr}_{\mathbb F/\mathbb F_2}(aa')=\mathrm{Tr}_{\mathbb E/\mathbb F_2}\bigl((e/j)\,aa'\bigr)=\mathrm{Tr}_{\mathbb E/\mathbb F_2}(aa')`$ because $`e/j`$ is odd. Its polar form $`\bigl((a,a'),(d,d')\bigr)\mapsto\mathrm{Tr}_{\mathbb E/\mathbb F_2}(ad'+da')`$ is nondegenerate on $`\mathbb E^2`$.

For $`\lambda\in\mathbb E`$, $`A_\lambda=\{(a,a'):a'=\lambda+\lambda^2a\}`$ is an affine subspace of dimension $`j`$. So is $`A_\infty=\{a=0\}`$.

For $`\lambda\in\mathbb F\setminus\mathbb E`$, $`A_\lambda`$ is empty. Indeed, if $`a'+\lambda^2a=\lambda`$ with $`a,a'\in\mathbb E`$, then either $`a=0`$ and $`\lambda=a'\in\mathbb E`$, or $`\lambda`$ is a root of a quadratic over $`\mathbb E`$. In the second case $`\lambda\in\mathbb F_{2^{2j}}\cap\mathbb F=\mathbb E`$, since $`\gcd(2j,e)=j`$.

So there are $`2^j+1`$ nonempty patches, each of dimension $`e+j`$. Any two of the sets $`A_\lambda`$ meet in exactly one point: $`a=1/(\lambda+\lambda')`$ for $`\lambda,\lambda'\in\mathbb E`$, and $`(0,\lambda)`$ with $`A_\infty`$. Group the patches into $`2^{j-1}`$ pairs and one single patch, and give each pair its common point. Then $`b\le2^{j-1}+1`$, and Theorem 7 applies. ∎

*Proof of Theorem A.* Take $`e=3j`$ in Corollary 8, so $`n=8j`$, and use $`\tau(4j)\le2^{2j}`$ from Lemma 2:

```math
\tau(8j)\le 2^{3j}+(2^j+1)(2^{2j}-1)+2^{j-1}+1=2\cdot2^{3j}+2^{2j}-2^{j-1}\le 3\cdot2^{3j}.
```

For other $`n`$ use $`\tau(n)\le\tau(8\lceil n/8\rceil)`$ (Lemma 1). The pencil contributes $`2^e=2^{3n/8}`$ phases, and the $`2^j+1`$ patches contribute about $`2^{n/8}\cdot\tau(n/2)\le2^{3n/8}`$; both terms have the same order. ∎

## 5. Circuits: proof of Corollary B and the equivalence

The circuit model follows Kawałek and Weiß, whose notation lists the levels from the inputs upward. Level 1 has $`\mathrm{AND}`$ gates of fan-in at most $`d`$; fan-in 1 is allowed. Level 2 has gates $`\mathrm{MOD}_p^{R}`$, which test whether the sum of their inputs modulo $`p`$ lies in $`R`$; they read only level-1 gates. Level 3 is a single gate $`\mathrm{MOD}_q^{R}`$, which reads only level-2 gates. Multiple wires are allowed. A gate $`\mathrm{MOD}_2`$ over $`\mathrm{AND}_d`$ gates computes $`P(x)\in\{0,1\}`$ for an arbitrary polynomial $`P`$ of degree at most $`d`$ over $`\mathbb F_2`$. Let $`S_q(n)`$ be the least number of gates $`\mathrm{MOD}_2`$ in an $`\mathrm{AND}_2\circ\mathrm{MOD}_2\circ\mathrm{MOD}_q`$ circuit for $`\mathrm{AND}_n`$.

**Lemma 9 (identity to circuit).** Let $`q`$ be an odd prime. Suppose $`\delta_0=\sum_{i=1}^{s}a_i\varphi_{P_i}`$ on $`\mathbb F_2^k`$, with $`a_i\in\mathbb F_q`$ and $`\deg P_i\le2`$, and let $`s'`$ be the number of nonconstant $`P_i`$ with $`a_i\ne0`$. Then $`\mathrm{AND}_{(q-1)k}`$ has an $`\mathrm{AND}_2\circ\mathrm{MOD}_2\circ\mathrm{MOD}_q`$ circuit with at most $`(q-1)s'`$ gates $`\mathrm{MOD}_2`$.

*Proof.* In $`\mathbb F_q`$, $`\varphi_P=1-2P`$, where $`P(x)\in\{0,1\}`$. Hence $`\sum_ia_iP_i(x)=(A-\delta_0(x))/2`$ with $`A=\sum_ia_i`$.

Split $`(q-1)k`$ variables into $`q-1`$ blocks $`B_1,\dots,B_{q-1}`$ of size $`k`$ and put

```math
T(x)=\sum_{l=1}^{q-1}\sum_i a_iP_i(x_{B_l})=\frac{(q-1)A-N_0(x)}{2},
```

where $`N_0(x)\in\{0,\dots,q-1\}`$ is the number of blocks equal to $`0`$. The map $`N_0\mapsto T`$ is injective modulo $`q`$. So $`x=0`$ if and only if $`T(x)=T^*:=(q-1)(A-1)/2`$.

Realize every pair $`(l,i)`$ with $`P_i`$ nonconstant and $`a_i\ne0`$ by one gate $`\mathrm{MOD}_2`$, wired $`a_i\in\{1,\dots,q-1\}`$ times into $`\mathrm{MOD}_q^{\{T^*\}}`$. Terms with $`a_i=0`$ are dropped, and constant $`P_i`$ only shift $`T^*`$. Finally replace $`x`$ by $`x+1^{(q-1)k}`$, which preserves degree. ∎

*Proof of Corollary B.* Every identity counted by $`\tau`$ has coefficients in $`\mathbb Z[1/2]`$, so it reduces modulo $`q`$; a coefficient that vanishes modulo $`q`$ only removes a gate. By Lemma 3, one phase may be taken constant, so $`s'\le\tau(k)-1`$. Apply Lemma 9 with $`k=\lceil n/(q-1)\rceil`$ and fix the surplus inputs to 1. ∎

**Lemma 10 (circuit to identity; standard).** If $`\mathrm{AND}_n`$ has an $`\mathrm{AND}_d\circ\mathrm{MOD}_2\circ\mathrm{MOD}_q`$ circuit with $`r`$ gates $`\mathrm{MOD}_2`$, then $`\delta_0`$ is an $`\mathbb F_q`$-combination of at most $`\sum_{i<q}\binom{r}{i}\le(r+1)^{q-1}`$ phases of degree at most $`d`$.

*Proof.* The top gate reads $`T(x)=\sum_i\alpha_iP_i(x)`$ modulo $`q`$, and $`P_i=(1-\varphi_{P_i})/2`$, so $`T`$ is an affine combination of the phases $`\varphi_{P_i}`$. The indicator of the accepting set is a polynomial of degree at most $`q-1`$ over $`\mathbb F_q`$, and products of phases are phases. Substitute $`x\mapsto x+1^n`$ to pass from $`\mathrm{AND}_n`$ to $`\delta_0`$. ∎

**The equivalence.** By Lemma 1 for $`\tau_q`$ and Fekete's lemma, $`\theta_q=\lim_n\log_2\tau_q(n)/n`$ exists. Lemma 9, applied with $`\tau_q`$ and Lemma 3, gives $`S_q(n)\le(q-1)\tau_q(\lceil n/(q-1)\rceil)`$. Lemma 10 gives $`\tau_q(n)\le(S_q(n)+1)^{q-1}`$. Hence

```math
\lim_{n\to\infty}\frac{\log_2S_q(n)}{n}=\frac{\theta_q}{q-1},
```

and the Constant Degree Hypothesis for $`\mathrm{AND}_2\circ\mathrm{MOD}_2\circ\mathrm{MOD}_q`$ circuits is equivalent to $`\theta_q>0`$. If $`\theta_q=0`$, both sides are 0, because $`S_q(n)\ge1`$.

## 6. Explicit identities

Every file in [`data/`](data/) lists integer weights $`w_k`$, a denominator $`N`$, a power of 2, and polynomials $`Q_k`$ such that $`\sum_kw_k(-1)^{Q_k(x)}=N\cdot[x=0]`$ on $`\mathbb F_2^n`$. The target is $`\delta_0`$, so the coefficients are $`w_k/N\in\mathbb Z[1/2]`$, and in every file $`N=2^{n/2}`$. Each file is a certificate for the bound on its own: it is checked by the programs of Section 7 and does not depend on Theorem A or on any other proof in this note. The files are not instances of Theorem A. The construction column records how it was found and what the note's theorems give for the same parameters.

For $`j=1`$, call $`t`$ *elliptic* if $`t(z)=1`$ for all $`z\ne0`$. It exists for every $`e\ge2`$: choose distinct $`u_1,u_2\in\mathbb F`$ of trace 1, which needs $`e\ge2`$, and $`w\in\mathbb F`$ with $`\mathrm{Tr}(wu_1)=0`$ and $`\mathrm{Tr}(wu_2)=1`$, which exists because $`u_1,u_2`$ are linearly independent. Put $`\rho(e_1)=1`$, $`\sigma(e_1)=u_1`$, $`\rho(e_2)=w`$ and $`\sigma(e_2)=u_2`$; then $`t(e_1)=t(e_2)=t(e_1+e_2)=1`$. With elliptic $`t`$, $`Z_0=\{0\}`$, so by Lemma 6 exactly two sets $`A_\lambda`$ are nonempty, both equal to $`\{0\}`$, and $`b=1`$.

The counts use $`\tau(4)\le4`$ (Lemma 2), $`\tau(5)\le\tau(6)\le7`$, $`\tau(8)\le\tau(2)\tau(6)=14`$, $`\tau(9)\le\tau(10)\le23`$ and $`\tau(12)\le45`$ (files and Lemma 1).

| $`n`$ | phases | $`2^{n/2}`$ | $`\log_2(\text{phases})/n`$ | file | construction |
| :---: | :---: | :---: | :---: | :--- | :--- |
| 6 | 7 | 8 | 0.4679 | `identity_n06.json` | found earlier by another construction; Theorem 7 with $`(e,j)=(2,1)`$, elliptic $`t`$, also gives $`2^2+2(\tau(2)-1)+1=7`$ |
| 10 | 23 | 32 | 0.4524 | `identity_n10.json` | Theorem 7, $`(e,j)=(4,1)`$, elliptic $`t`$: $`2^4+2(\tau(4)-1)+1=23`$ |
| 12 | 45 | 64 | 0.4577 | `identity_n12.json` | Theorem 7, $`(e,j)=(5,1)`$, elliptic $`t`$: $`2^5+2(\tau(5)-1)+1=45`$ |
| 14 | 71 | 128 | 0.4393 | `identity_n14.json` | Theorem 7, $`(e,j)=(5,2)`$, six patches with $`a_\lambda=1`$, $`b=3`$: $`2^5+6(\tau(6)-1)+3=71`$; $`(\rho,\sigma)`$ found by search |
| 16 | 132 | 256 | 0.4403 | `identity_n16.json` | Corollary 8, $`(e,j)=(6,2)`$: $`2^6+5(\tau(8)-1)+3=132`$ |
| 18 | 209 | 512 | 0.4282 | `identity_n18.json` | Theorem 7, $`(e,j)=(7,2)`$, six patches with $`a_\lambda=1`$, $`b=3`$: $`2^7+6(\tau(8)-1)+3=209`$; $`(\rho,\sigma)`$ found by search |
| 20 | 393 | 1024 | 0.4309 | `identity_n20.json` | Theorem 7, $`(e,j)=(8,2)`$, five patches with $`a_\lambda=1`$, two with $`a_\lambda=0`$, $`b=4`$, gives 396. The file has 393 because, with the sub-identities used, three phases coincide; the file is the certificate for 393 |
| 24 | 904 | 4096 | 0.4092 | `identity_n24.json` | Corollary 8, $`(e,j)=(9,3)`$, gives $`2^9+9(\tau(12)-1)+5=913`$. The file has 904 by a refinement, not proved here, in which a patch shares up to three linear phases with its neighbours; the file is the certificate for 904 |

Identities with no constant phase ($`n=6,14,18,24`$) should be shifted by Lemma 3 before Lemma 9 is applied, to reach the gate count $`(q-1)(\tau-1)`$.

Parameters for the searched cases. Field elements are written as integers in the polynomial basis, and $`\rho,\sigma`$ are given on the standard basis of $`Z`$:
- $`n=14`$: $`\mathbb F_{32}`$ with $`x^5+x^2+1`$, $`\rho=(1,2,9,10)`$, $`\sigma=(0,3,17,28)`$.
- $`n=18`$: $`\mathbb F_{128}`$ with $`x^7+x+1`$, $`\rho=(1,2,20,23)`$, $`\sigma=(0,3,81,29)`$.
- $`n=20`$: $`\mathbb F_{256}`$ with $`x^8+x^4+x^3+x+1`$, $`\rho=(1,32,21,52)`$, $`\sigma=(0,33,204,154)`$.

## 7. Verification

- **Identities.** [`verify_identities.c`](verify_identities.c) evaluates every phase along a Gray code at all $`2^n`$ points. [`verify_identities.py`](verify_identities.py) shares no code with it and splits each point into two halves. Both report all eight files as correct. Both also reject three deliberately corrupted files: a changed weight, an added monomial and a monomial of degree 3. The README gives a command that repeats the first of these tests. Both checkers also reject a denominator that is not a positive power of 2. Commands:

  ```
  cc -O2 -fopenmp -o /tmp/verify_identities verify_identities.c
  for f in data/*.json; do /tmp/verify_identities "$f"; done   # a few seconds
  python3 verify_identities.py                                 # about one minute, numpy >= 2.0
  ```
- **Proofs.** Theorem 7, Corollary 8, Theorem A and Lemma 9 were first written in a working journal in Polish. Separate AI instances, which did not see the working process, reviewed that journal. Errors they found concerned side remarks and summaries, not the theorems, and they have been corrected. This English text was then reviewed by another independent AI instance. It checked every proof line by line and found no mathematical errors. Its comments on definitions and wording are incorporated here. It also rebuilt Theorem 7 and Corollary 8 with its own program for $`(e,j)=(2,1),(3,1),(4,1),(5,1)`$ with elliptic $`t`$, for Corollary 8 with $`(2,2),(3,1),(3,3),(5,1),(6,2),(9,3)`$, and for 12 random nondegenerate $`(\rho,\sigma)`$. In every case the identity held at all points and the phase count equalled the formula. It also checked the Lemma 9 circuits for $`q=3,5,7`$ and $`n\le24`$. The review reports are not included. **No human has read these proofs.** The core, Lemma 6 to Theorem A, is about two pages.

## 8. Literature and context

- **The hypothesis.** Barrington, Straubing and Thérien (1990) formulated the Constant Degree Hypothesis. We did not obtain a confirmed copy of the 1990 paper; nothing here depends on its wording. Kawałek and Weiß, *Violating Constant Degree Hypothesis requires breaking symmetry*, [arXiv:2311.17440](https://arxiv.org/abs/2311.17440), give the circuit model used here. Their Theorem 2 gives the lower bound $`2^{n/(2dpq)}`$ for symmetric $`\mathrm{AND}_d\circ\mathrm{MOD}_p\circ\mathrm{MOD}_q`$ circuits. Pago, [arXiv:2604.04760](https://arxiv.org/abs/2604.04760), and Krishan–Sarma, [arXiv:2607.10236](https://arxiv.org/abs/2607.10236), treat symmetric modular circuits for $`\mathrm{AND}`$. None of these bounds is affected. Subexponential constructions for $`\mathrm{AND}_n`$ are known when the top modulus is composite or the depth is larger. Kawałek–Weiß cite Chapman–Williams (ITCS 2022) and Idziak–Kawałek–Krzaczkowski, [arXiv:2106.02947](https://arxiv.org/abs/2106.02947), for them. They concern a different model from the one here, where the top gate is $`\mathrm{MOD}_q`$ with $`q`$ prime and depth is fixed. Neither of the two papers we read states an upper bound below $`2^{n/2}`$ phases for the model here.
- **Upper bounds and Tsukiji's conjecture.** The only explicit upper bound we found is $`2^{n/2}`$. D. J. Saunders, *Investigating the power of circuits with MOD₆ gates*, [arXiv:1810.05603](https://arxiv.org/abs/1810.05603), works with characters $`2^{q(x)}`$ over $`\mathbb Z_3`$, where $`q`$ is a quadratic polynomial over $`\mathbb Z_2`$. His Definition 5.7 reads: "The n-weight of a function is the minimum number of degree n characters needed whose sum is equal to the function." Theorem 5.4 gives "The 2-weight of $`\mathrm{AND}_n`$ is $`\le 2^{n/2}`$". Conjecture 5.2, attributed to Tsukiji, states that it is exactly $`2^{n/2}`$.

- **Exact-count conjecture (independent of Theorem A).** An identity in `data/` maps to such a sum as follows. Reduce $`w_k/N`$ modulo 3, which is possible since $`N`$ is a power of 2. Each nonzero coefficient is 1 or $`2=-1`$, and $`-2^{q}=2^{q+1}`$ in $`\mathbb Z_3`$. So each phase with $`w_k\not\equiv0\pmod 3`$ becomes exactly one character, after substituting $`x\mapsto x+1^n`$ to pass from $`\delta_0`$ to $`\mathrm{AND}_n`$. So the number of phases with $`w_k\not\equiv0\pmod 3`$ bounds the 2-weight; `verify_identities.py` prints it as `mod3` for each file. It equals the phase count of Section 6 except for $`n=20`$, where two weights vanish modulo 3. Already $`n=6`$ contradicts Conjecture 5.2 as stated there. We have read only this secondary source, an unpublished student text, not Tsukiji's original formulation.
- **Lower bounds.** Sinha and Lovitz, [arXiv:2610.06819](https://arxiv.org/abs/2610.06819), give $`\Omega(n^2/\log n)`$ phases for an exact representation of $`\mathrm{AND}_n`$ with complex coefficients. This applies to $`\tau`$, since $`\mathbb Z[1/2]\subset\mathbb C`$. So $`n^2/\log n\lesssim\tau(n)\le2^{0.375n+o(n)}`$. We know of no exponential lower bound, for $`\tau`$ or for $`\tau_q`$.
- **Search scope and novelty.** An AI agent ran about 30 queries and read 34 items. The search covered names under which the problem appears: weight or 2-weight, the quadratic uncertainty principle, quadratic-phase rank and Clifford rank. It did **not** cover the most relevant area. By Lemma 5(2), $`G`$ is a quadratic vectorial bent function, and the construction decomposes its zero set into affine pieces. This is the setting of bent functions, partial spreads and Kerdock-type sets, and a similar decomposition may already exist there. Two further targeted searches, on zero sets of quadratic vectorial bent functions and partial spreads, and on point indicators as combinations of bent quadratic forms or Kerdock sets, found nothing direct, but they were short. Novelty should therefore be treated as unconfirmed.

## 9. Not included

The following results are computer-assisted or reviewed by AI only. They are unpublished and not part of this note:
- Results showing that this method stops at $`3/8`$. Within identities of the form "pencil plus patches of dimension $`n/2`$ covering the zero set", full gluing exists only for the family of Corollary 8. Under a covering assumption, the pencil dimension must satisfy $`e>3n/8-\log_2(1+3\cdot2^{-n/8})`$.
- Exact small values $`\tau(1),\dots,\tau(6)=2,2,4,4,7,7`$ and a lower bound $`\tau(7)\ge11`$, obtained by computer search. The independent reviewer confirmed $`\tau(3)=4`$ by brute force.
- Bounds for odd $`n`$, and later work on the size of $`\mathrm{AND}_2\circ\mathrm{MOD}_2\circ\mathrm{MOD}_3`$ circuits directly.

## 10. Open questions

1. Is $`\theta<3/8`$? This needs patches of dimension below $`n/2`$, configurations with a large uncovered remainder, or identities of a different type.
2. Exact values: $`\tau(7)\le\tau(8)\le14`$, and a computer search not included here suggests $`\tau(7)\ge11`$. Is $`\tau(10)=23`$?
3. Any lower bound better than $`n^2/\log n`$. The Constant Degree Hypothesis predicts $`\theta_q>0`$.
