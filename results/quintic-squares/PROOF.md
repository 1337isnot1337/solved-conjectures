# Squares of totally real quintics of even discriminant

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3359](https://github.com/1337isnot1337/solved-conjectures/issues/3359)

**Theorem.** Let $`f\in\mathbb Z[X]`$ be a monic irreducible totally real quintic. If $`2\mid\mathop{\mathrm{disc}}(f)`$, then a symmetric integer matrix of order ten has characteristic polynomial $`f^2`$.

This proves the even-discriminant case of [Elgamal, Conjecture 21](https://arxiv.org/pdf/2612.22046v2#page=9). The hypothesis is on the polynomial. It includes the case that the field discriminant is odd but the power basis has even index. We leave odd discriminants open.

## 1. A lattice with multiplication by $`i`$

Put $`K=\mathbb Q(\alpha)`$ for a root of $`f`$, let $`O`$ be its ring of integers and let $`D^{-1}`$ be the codifferent, the dual of $`O`$ for the trace pairing. We use $`E=K(i)`$ and the order $`R=O[i]`$. Write a bar for conjugation over $`K`$.

There is a prime ideal $`\mathfrak p`$ of $`O`$, away from two, that splits in $`E`$ and has the narrow ideal class of $`D^{-1}`$. In fact, at least one completion of $`K`$ above two has odd degree over $`\mathbb Q_2`$. Its ramification index is odd, so it cannot contain $`\mathbb Q_2(i)`$, even after an unramified extension. Thus $`E/K`$ ramifies at a finite prime. It meets the narrow Hilbert class field of $`K`$ only in $`K`$, since that class field is unramified at every finite prime and $`[E:K]=2`$. Apply the Chebotarev theorem to the compositum, prescribing the identity on $`E`$ and the Artin image of $`[D^{-1}]`$ on the narrow Hilbert class field.

Choose $`t\in K`$ totally positive with $`t\mathfrak p=D^{-1}`$. Since $`R`$ is maximal away from two, there is an invertible ideal $`I`$ of $`R`$ above $`\mathfrak p`$ with $`I\bar I=\mathfrak p R`$. At two $`I`$ is the whole order. On $`L=I`$ take the positive definite bilinear form
```math
 B(x,y)=\mathop{\mathrm{Tr}}_{K/\mathbb Q}
       \bigl(t\,\mathop{\mathrm{Re}}(x\bar y)\bigr),
 \qquad \mathop{\mathrm{Re}}(a+ib)=a .
```
The dual of $`R=O\oplus iO`$ is $`t^{-1}D^{-1}R`$. Testing against all multiples of each $`y\in I`$ by $`R`$ therefore gives
```math
 L^*=t^{-1}D^{-1}\bar I^{-1}=I .
```
Multiplication by $`i`$ is an isometry, and multiplication by $`\alpha`$ is self-adjoint with characteristic polynomial $`f^2`$. Thus it suffices to obtain an $`\alpha`$-stable lattice isometric to $`\mathbb Z^{10}`$ in this rational quadratic space.

A vector $`w`$ of an integral unimodular lattice is *characteristic* if $`B(w,x)\equiv B(x,x)\pmod 2`$ for every lattice vector $`x`$. The characteristic vectors form a single class modulo twice the lattice. By [Elkies’ theorem and the characteristic norm congruence](https://arxiv.org/pdf/math/9906019#page=1), every positive definite integral unimodular lattice of rank ten other than $`\mathbb Z^{10}`$ has a characteristic vector of squared length two. Indeed the squared length is ten modulo eight and can be chosen below ten.

Suppose $`L`$ is nonstandard and take such a $`w`$. Then $`iw`$ is also characteristic, so
```math
 u=(w-iw)/2,\qquad iu=(w+iw)/2
```
belong to $`L`$ and are orthogonal unit vectors. We will keep both vectors but make $`w=u+iu`$ cease to be characteristic. This suffices. A characteristic vector of squared length two in a lattice containing $`u,iu`$ has odd inner products with both. It must be $`\pm u\pm iu`$ and hence congruent to $`w`$ modulo twice that lattice.

## 2. The repeated factor

At two let $`M=O\otimes\mathbb Z_2`$, write $`b(x,y)=\mathop{\mathrm{Tr}}(txy)`$ on $`M`$, and put $`V=M/2M`$. We also write $`b`$ for the induced nondegenerate symmetric pairing on $`V`$. Thus $`L_2=M\oplus M`$ with the orthogonal sum of two copies of $`b`$. Multiplication by $`\alpha`$ induces a self-adjoint endomorphism $`T`$ of $`V`$ with characteristic polynomial $`f\bmod 2`$.

**Lemma.** If this characteristic polynomial is not square-free, there is a nonzero simple $`\mathbb F_2[T]`$-submodule $`W\subset V`$ with $`b(W,W)=0`$.

*Proof.* Take an irreducible factor $`g`$ of multiplicity at least two and its primary summand $`V_g`$. Write $`P=g(T)`$. If $`P`$ has nilpotency index $`a\ge2`$ there, $`P^{a-1}V_g`$ is nonzero and totally isotropic by self-adjointness and $`2(a-1)\ge a`$. Take a simple submodule of this image.

Otherwise $`V_g`$ has dimension at least two over $`k=\mathbb F_2[X]/(g)`$. The restriction of $`b`$ is the field trace of a symmetric $`k`$-bilinear pairing $`h`$. Indeed, define $`h(x,y)`$ by
```math
 \mathop{\mathrm{Tr}}_{k/\mathbb F_2}(c h(x,y))=b(cx,y)\qquad(c\in k)
```
and use self-adjointness and nondegeneracy of the finite-field trace. The map $`x\mapsto \sqrt{h(x,x)}`$ is $`k`$-linear, so its kernel contains a nonzero vector. Its $`k`$-line works. ∎

Our even-discriminant hypothesis gives precisely the repeated factor in the lemma. The simple module $`W`$ also has a symmetric $`\mathbb F_2`$-bilinear form $`F`$ with
```math
 F(Tx,y)=F(x,Ty),\qquad F(z,z)=1\text{ for some }z\in W .
```
Identify $`W`$ with $`k`$ and take $`F(x,y)=\mathop{\mathrm{Tr}}_{k/\mathbb F_2}(xy)`$. The square map is bijective and the trace is onto.

## 3. Two choices of a new lattice

We work first in $`L_2`$ and denote reduction modulo two by a subscript $`0`$. Let
```math
 N=\{(a,b')\in M\oplus M:\ (a+b')_0\in W^\perp\}.
```
Both $`u`$ and $`iu`$ belong to $`N`$. Indeed if $`u=(a,b')`$, then $`w=(a-b',a+b')`$. Testing the characteristic congruence against $`(0,x)`$ for $`x_0\in W`$ gives
```math
 b(a+b',x)\equiv b(x,x)\equiv0\pmod2 .
```
The congruence extends from $`L`$ to $`L_2`$ by reduction modulo two. The sum of the coordinates of $`iu`$ is the same modulo two.

For each of $`G=0,F`$, choose a linear map $`s:W\to V`$ with $`b(s(x),y)=G(x,y)`$ for $`x,y\in W`$. Such a map exists since $`V\to W^*`$ is onto. Fix the same lifts $`\tilde x\in M`$ of $`x\in W`$ for both choices. Take $`s=0`$ and zero lifts of its values when $`G=0`$. Let $`L_2(G)`$ be generated by $`N`$ and the vectors
```math
 r_G(x)=(\tilde x/2,\tilde x/2)+(\widetilde{s(x)},0)\qquad(x\in W).
```

* The cosets of these vectors modulo $`N`$ are independent of the lifts. A change of $`\tilde x`$ adds a diagonal pair, and a change of the second lift adds a pair in $`2L_2`$. The cosets therefore add linearly. They are distinct, as is seen in the second coordinate modulo $`M`$. Hence $`[L_2(G):N]=|W|=[L_2:N]`$.
* They pair integrally with $`N`$ by definition. In their mutual pairing, the term $`b(\tilde x,\tilde y)/2`$ is integral by isotropy. The two cross terms have sum integral by symmetry of $`G`$. Thus $`L_2(G)`$ is integral and, by the index equality, unimodular.
* Multiplication by $`\alpha`$ preserves $`N`$ by self-adjointness and invariance of $`W`$. It sends $`r_G(x)`$ to $`r_G(Tx)`$ modulo $`N`$, since $`Ts(x)-s(Tx)\in W^\perp`$ by the balancing identity for $`G`$. So both choices are stable.

To compare the characteristic congruence, use $`q(v)=B(v,v)-B(w,v)`$. Each $`q(r_G(x))`$ is integral at two. For $`x=z`$ as in Section 2, put $`d=(\widetilde{s(z)},0)`$ for the choice $`G=F`$. As $`d\in L_2`$, we have $`q(d)\equiv0\pmod2`$. Thus
```math
 q(r_F(z))-q(r_0(z))
 =q(d)+2B(r_0(z),d)
 \equiv b(z,s(z))=1\pmod2 .
```
For at least one choice $`w`$ is no longer characteristic.

Use that choice at two and keep $`L`$ at all odd primes. Explicitly, take the vectors in $`\tfrac12L`$ whose images at two lie in $`L_2(G)`$. Since $`2L_2\subseteq N\subseteq L_2(G)\subseteq \tfrac12L_2`$, reduction modulo $`2L`$ inside $`\tfrac12L`$ realizes the indicated local lattice. The resulting lattice is integral, unimodular and stable under $`\alpha`$. It contains $`u,iu`$, and $`w`$ fails the characteristic congruence there. By Section 1 it is isometric to $`\mathbb Z^{10}`$. Multiplication by $`\alpha`$ in an orthonormal integral basis proves the theorem. ∎
