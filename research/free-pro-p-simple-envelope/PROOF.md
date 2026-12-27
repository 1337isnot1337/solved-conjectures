# Free pro-p groups have compactly generated simple envelopes

> [!NOTE]
> The statements below were already established by [Barnea, Lynch, Schlage-Puchta and Vannacci](https://hexagonmath.org/abs/2612.03356v3) on 17 December 2026, or follow from their note by a short argument. This is a later, independent proof by a different method. See the [README](README.md) for the comparison.

Throughout, $`p`$ is a prime, homomorphisms between profinite groups are continuous, and "generated" means topologically generated for pro-$`p`$ groups. $`d(G)`$ is the minimal number of generators of a pro-$`p`$ group $`G`$ and $`\Phi(G)`$ is its Frattini subgroup. For a free group $`\Gamma`$ of finite rank $`r`$, $`\mathrm{SAut}(\Gamma)`$ is the group of automorphisms of determinant 1 on $`\Gamma/[\Gamma,\Gamma]\cong\mathbb Z^r`$.

[BELRVW] denotes Barnea, Ershov, Le Boudec, Reid, Vannacci and Weigel, *On commensurators of free groups and free pro-$`p`$ groups*, [arXiv:2507.04120v3](https://arxiv.org/abs/2507.04120v3).

## Results

Set $`m_p=4`$ for odd $`p`$ and $`m_2=6`$.

**Theorem 1.** Let $`\mathbf F`$ be the pro-$`p`$ completion of a free group $`F`$ of finite rank $`d\ge 2`$, and let $`n\ge1`$ satisfy $`p^{n-1}(d-1)\ge m_p`$. Let $`K`$ be a closed subgroup of $`\mathbf F`$ that is contained in every open subgroup $`U`$ of $`\mathbf F`$ of index at most $`p^n`$ and is invariant under $`\mathrm{SAut}(U\cap F)`$ for each such $`U`$. Then $`K=1`$.

**Corollary 2 (Kourovka 21.9, [BELRVW, Question 4]).** Let $`\mathbf F`$ be a non-abelian free pro-$`p`$ group of finite rank. There are finitely many open subgroups $`U_1,\dots,U_s`$ of $`\mathbf F`$, including $`\mathbf F`$, such that the only subgroup of $`\mathbf F`$ contained in every $`U_i`$ and characteristic in every $`U_i`$ is trivial.

**Corollary 3 ([BELRVW, Question 2]).** If $`(d,p)\ne(2,2)`$ and $`p^{n-1}(d-1)\ge m_p`$, then the normal subgroup $`K_n`$ of [BELRVW, Definition 11.3] is trivial and the compactly generated group $`L_n`$ of [BELRVW, Definition 11.1] is abstractly simple.

**Corollary 4 (Kourovka 19.10(b), [BELRVW, Question 1]).** Every non-abelian free pro-$`p`$ group of finite rank is an open subgroup of a compactly generated, abstractly simple, totally disconnected, locally compact group.

Theorem 1 follows from the next statement, which concerns subgroups of index $`p`$ only.

**Proposition 5.** Let $`\mathbf F`$ be the pro-$`p`$ completion of a free group $`\Gamma`$ of finite rank $`r\ge m_p+1`$. Let $`K`$ be a closed subgroup of $`\mathbf F`$ that is contained in every open subgroup $`U`$ of index $`p`$ and is invariant under $`\mathrm{SAut}(U\cap\Gamma)`$ for each such $`U`$. Then $`K=1`$.

The idea is to map $`\mathbf F`$ onto a pro-$`p`$ group $`P`$ in which two subgroups of index $`p`$ have so many automorphisms that the image of $`K`$ must be trivial. The groups $`P`$ come from $`\mathrm{SL}_2`$ over a local field together with a finite $`p`$-group $`S`$ of field automorphisms. The number of generators of $`P`$ is bounded, while $`S`$ can be any 2-generated finite $`p`$-group.

## 1. Lifting automorphisms

Let $`\Gamma`$ be free with basis $`x_1,\dots,x_r`$ and pro-$`p`$ completion $`U`$. Since $`U`$ is finitely generated, $`\mathrm{Aut}(U)`$ is a profinite group for the topology of uniform convergence. Automorphisms of $`\Gamma`$ extend to $`U`$. Let $`A(\Gamma)`$ be the closure of $`\mathrm{SAut}(\Gamma)`$ in $`\mathrm{Aut}(U)`$. It is a compact group.

**Lemma 6.** Let $`R`$ be a pro-$`p`$ group with $`d(R)\le r-1`$, and let $`\psi_1,\psi_2:U\to R`$ be surjective homomorphisms. Then $`\psi_1\circ\alpha=\psi_2`$ for some $`\alpha\in A(\Gamma)`$.

*Proof.* First let $`R`$ be finite. A homomorphism $`\psi:U\to R`$ corresponds to the tuple $`(\psi(x_1),\dots,\psi(x_r))`$, and it is surjective exactly when the tuple generates $`R`$. Composing $`\psi`$ on the right with the automorphisms $`x_i\mapsto x_ix_j^{\pm1}`$ and $`x_i\mapsto x_j^{\pm1}x_i`$ of $`\Gamma`$ $`(i\ne j)`$, which lie in $`\mathrm{SAut}(\Gamma)`$, multiplies the $`i`$-th entry on either side by the $`j`$-th entry or its inverse. We show that such moves connect any two generating $`r`$-tuples. Two consequences of the moves are used.

- If the entries other than the $`i`$-th generate $`R`$, the $`i`$-th entry can be changed to any element of $`R`$.
- If the $`i`$-th entry is 1, the $`j`$-th entry $`g`$ can be moved there, leaving 1 in position $`j`$: multiply the $`i`$-th entry by the $`j`$-th, then the $`j`$-th by the inverse of the $`i`$-th.

Let $`k=d(R)\le r-1`$. Given a generating tuple, choose $`k`$ entries whose images form a basis of $`R/\Phi(R)`$. They generate $`R`$. Change the other entries to 1 and move the chosen ones to the first $`k`$ positions. So it suffices to connect $`(g_1,\dots,g_k,1,\dots,1)`$ with $`(h_1,\dots,h_k,1,\dots,1)`$, where both $`(g_i)`$ and $`(h_i)`$ generate $`R`$. Suppose we have reached a generating tuple $`(h_1,\dots,h_j,g_{j+1},\dots,g_k,1,\dots,1)`$ with $`j<k`$, where the $`g_i`$ may have changed. Change the entry in position $`k+1\le r`$ to $`h_{j+1}`$. The images of $`h_1,\dots,h_{j+1}`$ in $`R/\Phi(R)`$ are linearly independent, so by the exchange property there is an $`i`$ with $`j<i\le k`$ such that the images of $`h_1,\dots,h_{j+1}`$ and of the $`g_l`$ with $`l\ne i`$ form a basis. These elements generate $`R`$, so the entry $`g_i`$ can be changed to 1. Using the empty position, move the entries so that $`h_{j+1}`$ is in position $`j+1`$ and the remaining $`g_l`$ are in positions $`j+2,\dots,k`$. This completes the induction and the finite case.

In general, let $`V`$ run over the open normal subgroups of $`R`$. The set $`A_V`$ of all $`\alpha\in A(\Gamma)`$ with $`\psi_1\alpha\equiv\psi_2`$ modulo $`V`$ is closed. It is non-empty by the finite case applied to $`R/V`$, since $`d(R/V)\le d(R)`$. As $`A_V\cap A_W\supseteq A_{V\cap W}`$ and $`A(\Gamma)`$ is compact, some $`\alpha`$ lies in all $`A_V`$. $`\square`$

## 2. Free pro-p groups and 2-generated quotients

**Lemma 7.** Let $`\mathbf F`$ be a free pro-$`p`$ group of finite rank $`r\ge2`$ and $`1\ne k\in\mathbf F`$. There are a finite $`p`$-group $`S`$ with $`d(S)\le2`$ and a surjective homomorphism $`\psi:\mathbf F\to S`$ with $`\psi(k)\ne1`$.

*Proof.* If $`r=2`$, this holds because $`\mathbf F`$ is a pro-$`p`$ group. Let $`r\ge3`$. By induction it suffices to find a surjective homomorphism $`\chi`$ from $`\mathbf F`$ onto a free pro-$`p`$ group $`\mathbf H`$ of rank $`r-1`$ with $`\chi(k)\ne1`$.

Let $`x_1,\dots,x_{r-1},t`$ be a basis of $`\mathbf F`$ and let $`\mathbf H`$ be generated by $`x_1,\dots,x_{r-1}`$. Embed $`\mathbf F`$ in the units of $`\mathbb F_p\langle\langle X_1,\dots,X_{r-1},T\rangle\rangle`$ by $`x_i\mapsto1+X_i`$, $`t\mapsto1+T`$. Let $`b`$ be the least $`T`$-degree of a monomial occurring in $`k-1`$, and let $`a`$ be the least degree in the $`X_i`$ among the occurring monomials of $`T`$-degree $`b`$. Let $`\kappa\ne0`$ be the part of $`k-1`$ of $`T`$-degree $`b`$ and $`X`$-degree $`a`$. Choose a power $`q`$ of $`p`$ with $`q>a`$ and put
```math
w=(x_2x_1^{q})(x_1^{q}x_2)^{-1}\in\mathbf H,\qquad v=X_2X_1^{q}-X_1^{q}X_2 .
```
Since $`x_1^q=1+X_1^q`$, we have $`w-1=v\,(x_1^qx_2)^{-1}`$, so $`w-1`$ is $`v`$ plus terms of degree greater than $`q+1`$. Let $`\chi:\mathbf F\to\mathbf H`$ fix each $`x_i`$ and send $`t`$ to $`w`$. It is surjective. It extends to power series with $`T\mapsto w-1`$, and a monomial of $`T`$-degree $`b'`$ and $`X`$-degree $`a'`$ goes to a series whose terms have degree at least $`a'+(q+1)b'`$. For the monomials occurring in $`k-1`$ outside $`\kappa`$, either $`b'=b`$ and $`a'>a`$, or $`b'\ge b+1`$ and $`(q+1)b'\ge(q+1)b+q+1>(q+1)b+a`$. Hence the part of $`\chi(k)-1`$ of degree $`a+(q+1)b`$ is $`\kappa(X,v)`$, obtained from $`\kappa`$ by substituting $`v`$ for $`T`$. We show that it is not zero.

Order the letters so that $`X_2>X_1`$ and compare words of equal length lexicographically. This order is compatible with multiplication, and the largest word of $`v`$ is $`X_2X_1^q`$. For a word $`W=w_0Tw_1T\cdots Tw_b`$ occurring in $`\kappa`$, where the $`w_i`$ are words in the $`X_i`$ of total length $`a`$, the largest word of $`W(X,v)`$ is
```math
W^*=w_0\,X_2X_1^q\,w_1\,X_2X_1^q\cdots X_2X_1^q\,w_b ,
```
with coefficient 1. The word $`W`$ can be recovered from $`W^*`$. Each block $`X_1^q`$ is preceded by the letter $`X_2`$, so it begins a maximal run of the letter $`X_1`$, and different blocks lie in different runs. A maximal run that contains no block consists of letters of the $`w_i`$ and has length at most $`a<q`$. So the maximal runs of $`X_1`$ of length at least $`q`$ correspond to the blocks. In each of them, replacing the first $`q`$ letters and the preceding $`X_2`$ by $`T`$ gives back $`W`$. Thus distinct $`W`$ have distinct $`W^*`$, and the largest of the words $`W^*`$ occurs in $`\kappa(X,v)`$ with non-zero coefficient. Therefore $`\chi(k)\ne1`$. $`\square`$

## 3. The groups P

**Lemma 8 (Witt).** Let $`S`$ be a finite $`p`$-group with $`d(S)\le2`$. Then $`S`$ acts faithfully by continuous field automorphisms on $`E=\mathbb F_p((u))`$ so that $`\sigma(u)\in u+u^2\mathbb F_p[[u]]`$ for all $`\sigma\in S`$.

*Proof.* This is a case of the known fact that every finite $`p`$-group embeds in the Nottingham group ([Camina](https://doi.org/10.1006/jabr.1997.7081) proves this for all countably based pro-$`p`$ groups). Here is a direct argument. Let $`E_0=\mathbb F_p((t))`$ with absolute Galois group $`G_0`$ and let $`k=d(S)`$. Every non-zero $`\mathbb F_p`$-combination $`a`$ of $`t^{-1}`$ and $`t^{-p-1}`$ has a pole of order prime to $`p`$, so $`x^p-x=a`$ defines a totally ramified extension of degree $`p`$. Adjoining the roots for the first $`k`$ of these two elements gives a surjection $`G_0\to\mathbb F_p^k\cong S/\Phi(S)`$ such that all the corresponding extensions of degree $`p`$ are totally ramified. Since $`E_0`$ has characteristic $`p`$, $`\mathrm{cd}_p(G_0)\le1`$ (Serre, *Galois Cohomology*, II.2.2, Proposition 3), so the surjection lifts to a homomorphism $`G_0\to S`$ (ibid., I.3.4, Proposition 16). It is surjective because its image generates $`S`$ modulo $`\Phi(S)`$. Let $`E/E_0`$ be the corresponding Galois extension with group $`S`$. If it were not totally ramified, it would contain an unramified extension of $`E_0`$ of degree $`p`$. That extension corresponds to a subgroup of index $`p`$ in $`S`$, which contains $`\Phi(S)`$, so it is one of the totally ramified extensions above, a contradiction. Hence $`E`$ has residue field $`\mathbb F_p`$ and $`E=\mathbb F_p((u))`$ for a uniformizer $`u`$. The group $`S`$ preserves the valuation and acts trivially on the residue field. So $`\sigma\mapsto\sigma(u)/u`$ modulo $`u`$ is a homomorphism from $`S`$ to $`\mathbb F_p^\times`$, which is trivial because $`S`$ is a $`p`$-group. $`\square`$

Fix $`S`$ and $`E`$ as in Lemma 8 and put $`O=\mathbb F_p[[u]]`$, $`G=\mathrm{SL}_2(E)`$. The group $`S`$ acts on $`G`$ through the matrix entries. Let
```math
B_1=\mathrm{SL}_2(O),\qquad
B_2=\left\{\begin{pmatrix}a&u^{-1}b\\uc&d\end{pmatrix}:a,b,c,d\in O,\ ad-bc=1\right\},
```
```math
I=\left\{\begin{pmatrix}a&b\\uc&d\end{pmatrix}\in\mathrm{SL}_2(O):a\equiv d\equiv1\bmod u\right\},\qquad P=I\rtimes S\subset G\rtimes S .
```
These subgroups of $`G`$ are $`S`$-invariant. $`I`$ is a pro-$`p`$ group, so $`P`$ is a pro-$`p`$ group, with the projection $`\pi:P\to S`$. Write $`e(b)=\begin{pmatrix}1&b\\0&1\end{pmatrix}`$ and $`f(c)=\begin{pmatrix}1&0\\c&1\end{pmatrix}`$.

**Lemma 9.** $`d(P)\le m_p`$.

*Proof.* Since $`d(S)\le2`$, it is enough to show that $`d(I)\le2`$ for odd $`p`$ and $`d(I)\le4`$ for $`p=2`$. For $`a\in1+uO`$ let $`h(a)`$ be the diagonal matrix with entries $`a,a^{-1}`$. Every element of $`I`$ with upper left entry $`a`$ has the form $`f(c)h(a)e(b)`$ with $`c\in uO`$ and $`b\in O`$. For $`a=1+c`$ with $`c\in uO`$ we have $`e(1)f(c)=f(c/a)h(a)e(1/a)`$. So $`I`$ is generated by $`e(O)`$ and $`f(uO)`$.

Take $`a=1+u`$. The commutators of $`h(a)`$ with $`e(b)`$ and $`f(c)`$ are $`e((a^2-1)b)`$ and $`f((a^{-2}-1)c)`$. Here $`a^2-1=u(2+u)`$ generates the ideal $`uO`$ for odd $`p`$ and $`u^2O`$ for $`p=2`$, and so does $`a^{-2}-1`$. Hence $`[I,I]`$ contains $`e(uO)`$ and $`f(u^2O)`$ for odd $`p`$, and it contains $`e(u^2O)`$ and $`f(u^3O)`$ for $`p=2`$. So $`I/\Phi(I)`$ is generated by the images of $`e(1),f(u)`$ for odd $`p`$ and by the images of $`e(1),e(u),f(u),f(u^2)`$ for $`p=2`$. $`\square`$

**Lemma 10.** There are open subgroups $`R_1,R_2`$ of index $`p`$ in $`P`$ such that $`B_i`$ normalizes $`R_i`$ in $`G\rtimes S`$ for $`i=1,2`$.

*Proof.* Let $`\rho_1:B_1\to\mathrm{SL}_2(\mathbb F_p)`$ be reduction modulo $`u`$, and let $`\rho_2:B_2\to\mathrm{SL}_2(\mathbb F_p)`$ send the matrix displayed above to the reduction of $`\begin{pmatrix}a&b\\c&d\end{pmatrix}`$. The second map is conjugation by a diagonal matrix over $`E`$ followed by reduction, so both are homomorphisms. For $`\sigma\in S`$ and $`x\in B_i`$ we have $`\rho_i(\sigma(x))=\rho_i(x)`$, because $`\sigma`$ acts trivially on $`O/uO`$ and $`\sigma(u)/u\equiv1`$ modulo $`u`$. Therefore $`x\sigma\mapsto\rho_i(x)`$ is a homomorphism $`B_i\rtimes S\to\mathrm{SL}_2(\mathbb F_p)`$. Its kernel $`R_i=\ker(\rho_i)\rtimes S`$ is normalized by $`B_i`$. One checks that $`\ker(\rho_i)\subset I`$, that $`\rho_1(I)`$ is the group of upper unitriangular matrices and that $`\rho_2(I)`$ is the group of lower unitriangular matrices. Both have order $`p`$, so $`R_i`$ has index $`p`$ in $`P`$. $`\square`$

**Lemma 11.** Let $`M`$ be a subgroup of $`P`$ that is normalized by $`B_1`$ and $`B_2`$. Then $`M=1`$.

*Proof.* The matrices $`w_1=\begin{pmatrix}0&1\\-1&0\end{pmatrix}\in B_1`$ and $`w_2=\begin{pmatrix}0&u^{-1}\\-u&0\end{pmatrix}\in B_2`$ satisfy $`w_1w_2^{-1}=h`$, where $`h`$ is the diagonal matrix with entries $`u,u^{-1}`$. So $`h`$ normalizes $`M`$, and it normalizes $`M_0=M\cap G\subset I`$. If $`\begin{pmatrix}a&b\\c&d\end{pmatrix}\in M_0`$, then $`\begin{pmatrix}a&u^{2j}b\\u^{-2j}c&d\end{pmatrix}\in I`$ for all $`j\in\mathbb Z`$, hence $`b=c=0`$ and $`d=a^{-1}`$. Conjugating by $`e(1)\in B_1`$ gives an element of $`M_0`$ with upper right entry $`a^{-1}-a`$, so $`a^2=1`$. Since $`a\equiv1`$ modulo $`u`$, it follows that $`a=1`$, both for odd $`p`$ and for $`p=2`$. Thus $`M_0=1`$.

Now let $`g\sigma\in M`$ with $`g\in I`$, $`\sigma\in S`$, and let $`x\in B_1`$. Then $`(g\sigma)x(g\sigma)^{-1}x^{-1}=g\sigma(x)g^{-1}x^{-1}`$ lies in $`G`$, and it lies in $`M`$ because $`x`$ normalizes $`M`$. So it is trivial, and $`g\sigma(x)g^{-1}=x`$ for all $`x\in B_1`$. For $`x=e(1)`$ and $`x=f(1)`$, which $`\sigma`$ fixes, this shows that $`g`$ is a scalar matrix. As before, $`g=1`$. For $`x=e(u)`$ we get $`\sigma(u)=u`$. So $`\sigma`$ acts trivially on $`E`$, and $`\sigma=1`$ since the action is faithful. $`\square`$

## 4. Proof of Proposition 5 and Theorem 1

*Proof of Proposition 5.* Suppose that $`1\ne k\in K`$. Take $`S`$ and $`\psi:\mathbf F\to S`$ from Lemma 7, and form $`P`$ and $`\pi:P\to S`$ for this $`S`$. By Lemma 9, $`d(P)\le m_p\le r-1`$, so there is a surjection $`\varphi_0:\mathbf F\to P`$. By Lemma 6 applied to the surjections $`\pi\varphi_0`$ and $`\psi`$ onto $`S`$, there is an automorphism $`\alpha`$ of $`\mathbf F`$ with $`\pi\varphi_0\alpha=\psi`$. Put $`\varphi=\varphi_0\alpha`$. This is a surjection $`\mathbf F\to P`$ with $`\pi\varphi=\psi`$.

Let $`M=\varphi(K)`$ and let $`i\in\{1,2\}`$. The subgroup $`U_i=\varphi^{-1}(R_i)`$ is open of index $`p`$ in $`\mathbf F`$, so $`K\subseteq U_i`$. Let $`\Gamma_i=U_i\cap\Gamma`$. It is a free group of rank $`p(r-1)+1`$ and is dense in $`U_i`$, which is a free pro-$`p`$ group of the same rank. So a basis of $`\Gamma_i`$ is a basis of $`U_i`$, and $`U_i`$ is the pro-$`p`$ completion of $`\Gamma_i`$. By the Schreier bound,
```math
d(R_i)\le p(d(P)-1)+1\le p(r-2)+1\le p(r-1).
```
Let $`y\in B_i`$, and let $`c_y`$ be the automorphism of $`R_i`$ given by conjugation by $`y`$ (Lemma 10). Let $`\varphi_i:U_i\to R_i`$ be the restriction of $`\varphi`$. Lemma 6, applied to $`\Gamma_i`$ and the surjections $`\varphi_i`$ and $`c_y\varphi_i`$, gives $`\alpha\in A(\Gamma_i)`$ with $`\varphi_i\alpha=c_y\varphi_i`$. Since $`K`$ is closed and invariant under $`\mathrm{SAut}(\Gamma_i)`$, it is invariant under the closure $`A(\Gamma_i)`$, so $`\alpha(K)=K`$. Therefore
```math
yMy^{-1}=c_y\varphi_i(K)=\varphi_i\alpha(K)=\varphi_i(K)=M .
```
So $`M`$ is normalized by $`B_1`$ and $`B_2`$, and $`M=1`$ by Lemma 11. This contradicts $`\pi\varphi(k)=\psi(k)\ne1`$. $`\square`$

*Proof of Theorem 1.* Let $`V`$ be an open subgroup of index $`p^{n-1}`$ in $`\mathbf F`$. As above, $`V`$ is the pro-$`p`$ completion of the free group $`\Gamma=V\cap F`$, whose rank is $`p^{n-1}(d-1)+1\ge m_p+1`$. A subgroup $`U`$ of index $`p`$ in $`V`$ has index $`p^n`$ in $`\mathbf F`$, and $`U\cap\Gamma=U\cap F`$. So $`K`$ satisfies the hypotheses of Proposition 5 in $`V`$, and $`K=1`$. $`\square`$

## 5. Proofs of the corollaries

*Corollary 2.* Choose a free group $`F`$ on a basis of $`\mathbf F`$ and $`n`$ with $`p^{n-1}(d-1)\ge m_p`$. Take for $`U_1,\dots,U_s`$ all open subgroups of $`\mathbf F`$ of index at most $`p^n`$. There are finitely many. Let $`K`$ be a subgroup contained in every $`U_i`$ and characteristic in every $`U_i`$. Its closure is also contained in every $`U_i`$ and invariant under $`\mathrm{Aut}(U_i)`$, which contains $`\mathrm{SAut}(U_i\cap F)`$. By Theorem 1 the closure is trivial. $`\square`$

*Corollary 3.* $`K_n`$ is the normal core of $`\mathbf F`$ in $`L_n`$, so it is closed. By [BELRVW, Corollary 11.10] it is contained in every open subgroup $`U`$ of $`\mathbf F`$ of index at most $`p^n`$ and is invariant under $`\mathrm{SAut}(U\cap F)`$ for each such $`U`$. By Theorem 1, $`K_n=1`$. By [BELRVW, Corollary 11.6], $`L_n`$ is abstractly simple when $`(d,p)\ne(2,2)`$ and $`K_n=1`$. So condition (3) of [BELRVW, Corollary 11.15] holds, and with it all four equivalent conditions there. $`\square`$

*Corollary 4.* If $`(d,p)\ne(2,2)`$, the group $`L_n`$ of Corollary 3 has the stated properties. It is a compactly generated open subgroup of the totally disconnected locally compact group $`\mathrm{Comm}(\mathbf F)`$ and contains $`\mathbf F`$ as an open subgroup.

Let $`d=p=2`$. Let $`\mathbf U`$ be an open subgroup of index 2 in $`\mathbf F`$ and $`U=\mathbf U\cap F`$, a free group of rank 3. Since $`U`$ is open in the pro-$`2`$ topology of $`F`$, $`\mathrm{Comm}_2(U)=\mathrm{Comm}_2(F)`$ and $`\mathrm{Comm}(\mathbf U)=\mathrm{Comm}(\mathbf F)`$. By [BELRVW, Corollary 7.5], $`\mathrm{SComm}_2(U)`$ has index at most 2 in $`\mathrm{Comm}_2(F)`$, so it is a non-trivial normal subgroup. By [BELRVW, Theorem 9.1] it contains $`\mathrm{SComm}_2(F)`$, which contains $`F`$. The closure of $`\mathrm{SComm}_2(U)`$ in $`\mathrm{Comm}(\mathbf F)`$ therefore contains $`\mathbf F`$. By [BELRVW, Observation 11.2] this closure is the union of the ascending sequence of open subgroups $`L_n(U)`$ formed from $`U`$. Since $`\mathbf F`$ is compact, $`\mathbf F\subset L_n(U)`$ for all large $`n`$, and $`L_n(U)`$ is abstractly simple for all large $`n`$ by Corollary 3 for rank 3. $`\square`$

## Remarks

1. For $`n=1`$ the condition in Theorem 1 is $`d\ge5`$ for odd $`p`$ and $`d\ge7`$ for $`p=2`$. In these ranks no non-trivial subgroup of an open subgroup $`U`$ of index $`p`$ is invariant under both $`\mathrm{Aut}(F)`$ and $`\mathrm{Aut}(U\cap F)`$, because $`\mathrm{Aut}(F)`$ permutes the subgroups of index $`p`$ transitively. This answers the question before Section 7 of [BELRVW] in these ranks. We make no claim about small $`n`$ in the other ranks.
2. The construction in Corollary 4, which takes place inside $`\mathrm{Comm}(\mathbf F)`$, also solves [BELRVW, Problem 3], since a simple group that is not compact has no non-trivial compact normal subgroup.
3. Corollaries 3 and 4 rely on the cited results of [BELRVW]. Theorem 1 and Corollary 2 do not.
