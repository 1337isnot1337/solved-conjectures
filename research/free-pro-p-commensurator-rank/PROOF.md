# Abstract isomorphisms between commensurators of free pro-p groups

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

This answers [Question 8](https://arxiv.org/pdf/2507.04120v3#page=54) of Barnea, Ershov, Le Boudec, Reid, Vannacci and Weigel, *On commensurators of free groups and free pro-p groups*.

## 1. Statement

Let $`p`$ and $`q`$ be primes. Let $`E`$ be a free pro-$`q`$ group of finite rank $`e\ge2`$ and $`F`$ a free pro-$`p`$ group of finite rank $`d\ge2`$. Elements of $`\mathrm{Comm}(F)`$ are isomorphisms of topological groups between open subgroups of $`F`$. Two of them are equal if they agree on some open subgroup.

**Theorem.** Let $`\psi:\mathrm{Comm}(E)\to\mathrm{Comm}(F)`$ be an isomorphism of abstract groups. Then $`p=q`$, and there is an isomorphism of topological groups $`\varphi:E_1\to F_1`$ between open subgroups $`E_1\le E`$ and $`F_1\le F`$ such that $`\psi(g)=\varphi g\varphi^{-1}`$ for every $`g`$. In particular $`\psi`$ is a homeomorphism.

**Corollary 1 (Question 8).** For a fixed prime $`p`$ and $`d,e\ge2`$, the groups $`\mathrm{Comm}(F_d)`$ and $`\mathrm{Comm}(F_e)`$ are isomorphic as abstract groups if and only if $`(d-1)/(e-1)=p^s`$ for some $`s\in\mathbb Z`$.

**Corollary 2.** Every automorphism of the abstract group $`\mathrm{Comm}(F)`$ is inner.

*Proof of the corollaries.* An open subgroup of index $`p^k`$ in $`F_d`$ is free pro-$`p`$ of rank $`1+p^k(d-1)`$. If the commensurators are isomorphic, the Theorem gives open subgroups of $`F_d`$ and $`F_e`$ of equal rank, so $`p^k(d-1)=p^l(e-1)`$ for some $`k,l\ge0`$. Conversely, if this equation holds then $`F_d`$ and $`F_e`$ have isomorphic open subgroups, and the commensurators are isomorphic. For Corollary 2 take $`E=F`$. Then $`\varphi`$ is an element of $`\mathrm{Comm}(F)`$, and $`\psi`$ is conjugation by it. $`\square`$

## 2. Conventions and standard facts

Write $`B=\mathrm{Comm}(F)`$. An element $`x\in F`$ is identified with conjugation by $`x`$. This embeds $`F`$ in $`B`$, and $`B`$ is a Hausdorff topological group in which $`F`$, with its pro-$`p`$ topology, is an open subgroup. If $`g\in B`$ is represented by $`g:U_1\to U_2`$ and $`x\in U_1`$, then $`gxg^{-1}=g(x)`$ in $`B`$.

Generation is topological for profinite groups, $`\overline X`$ is the closure of $`X`$, and $`\amalg`$ is the free pro-$`p`$ product. A subgroup $`H`$ of a group $`G`$ is *commensurated* if $`H\cap gHg^{-1}`$ has finite index in $`H`$ and in $`gHg^{-1}`$ for every $`g\in G`$. The subgroup $`F`$ is commensurated in $`B`$, because $`F`$ and $`gFg^{-1}`$ are compact and open. The intersection of two commensurated subgroups is commensurated.

1. The group $`F`$ is torsion-free. The centralizer in $`F`$ of a nontrivial element is isomorphic to $`\mathbb Z_p`$, so it is not open. An open subgroup of index $`p^k`$ is free pro-$`p`$ of rank $`1+p^k(d-1)`$.
2. ([Lubotzky 1982, Theorem 3.2](https://doi.org/10.1016/0022-4049(82)90086-X), the pro-$`p`$ form of a theorem of M. Hall.) A finitely generated closed subgroup $`C`$ of $`F`$ is a free factor of an open subgroup $`U=C\amalg D`$. The subgroup $`C`$ has infinite index in $`F`$ if and only if $`D\ne1`$.
3. If $`U=C\amalg D`$ with $`D\ne1`$ and $`k\ge0`$, then $`U`$ has an open subgroup of index $`p^k`$ of which $`C`$ is a free factor. To see this, let $`t`$ be a member of a basis of $`D`$ and let $`\chi:U\to\mathbb Z/p^k`$ send $`t`$ to 1 and the rest of a basis of $`U`$ to 0. Let $`X`$ be the rest of the basis. Then $`\ker\chi`$ has the basis $`\{t^{p^k}\}\cup\{t^jxt^{-j}:x\in X,\ 0\le j<p^k\}`$.
4. If $`U`$ is open in $`F`$ then the centralizer $`C_B(U)`$ is trivial. Indeed, let $`g`$ centralize $`U`$. For $`x\in U`$ in the domain of $`g`$ we have $`g(x)=x`$ in $`B`$, so also in $`F`$. Hence $`g`$ is the identity on an open subgroup.
5. If $`C\le F`$ is closed, finitely generated and of infinite index, then $`C_B(C)\ne1`$. Indeed, write $`U=C\amalg D`$ as in 2, with $`D\neq 1`$. The automorphism of $`U`$ that inverts one member $`t`$ of a basis of $`D`$ and fixes $`C`$ and the other members centralizes $`C`$. It is nontrivial in $`B`$ because it fixes no nontrivial power of $`t`$.

**Lemma 1.** Let $`C,C'\le F`$ be finitely generated closed subgroups of infinite index with the same rank. Then $`gCg^{-1}=C'`$ for some $`g\in B`$. Any two nontrivial elements of $`F`$ are conjugate in $`B`$.

*Proof.* Write $`U=C\amalg D`$ and $`U'=C'\amalg D'`$ as in fact 2. The ranks of $`U`$ and $`U'`$ are $`1+p^k(d-1)`$ and $`1+p^l(d-1)`$ for some $`k,l`$. By fact 3 we may shrink one of them so that the ranks agree. Then $`D`$ and $`D'`$ have equal rank, and any isomorphism $`C\to C'`$ extends to an isomorphism $`g:U\to U'`$. For nontrivial $`x,x'\in F`$ apply this to $`C=\overline{\langle x\rangle}`$, $`C'=\overline{\langle x'\rangle}`$ and the isomorphism that sends $`x`$ to $`x'`$. $`\square`$

## 3. Closed commensurated subgroups

**Lemma 2.** Let $`C`$ be a nontrivial closed subgroup of $`F`$ that is commensurated in $`B`$. Then $`C`$ is open in $`F`$.

*Proof.* *Powers.* Let $`x\in F`$. We claim that $`x^{p^k}\in C`$ for some $`k`$. Let $`x\neq 1`$ and pick $`1\ne c\in C`$. By Lemma 1, $`x=gcg^{-1}`$ for some $`g\in B`$. Since $`C\cap gCg^{-1}`$ has finite index in $`gCg^{-1}`$, some power $`x^n`$ with $`n\ge1`$ lies in $`C`$. Since $`C`$ is closed, it contains $`x^{p^k}`$, where $`p^k`$ is the largest power of $`p`$ dividing $`n`$.

*A normal part.* The closed sets $`\{x\in F:x^{p^k}\in C\}`$ cover the compact group $`F`$. By the Baire category theorem there are $`k`$, an open normal subgroup $`V`$ of $`F`$ and $`a\in F`$ such that $`(av)^{p^k}\in C`$ for all $`v\in V`$. Let $`W`$ be the closed subgroup generated by these powers. Then $`W\le C`$. Conjugation by an element of $`V`$ maps $`aV`$ to itself, so $`V`$ normalizes $`W`$. As $`F`$ is torsion-free, $`W`$ is infinite, and $`N=W\cap V`$ is a nontrivial closed normal subgroup of $`V`$ contained in $`C`$.

*A finitely generated complement.* Pick $`1\ne x\in N`$. By fact 2, applied in $`V`$, there is an open subgroup $`U=\overline{\langle x\rangle}\amalg Y`$ of $`V`$. The rank $`m`$ of $`Y`$ is at least 1, and $`Y`$ has infinite index in $`F`$. We show that $`Y\cap C`$ has finite index in $`Y`$. Let $`y`$ belong to a basis of $`Y`$ and choose $`r`$ with $`p^r\ge m`$. By fact 3, applied to $`U`$ and $`t=y`$, the elements $`y^{p^r}`$ and $`y^jxy^{-j}`$ for $`0\le j<p^r`$ are part of a basis of an open subgroup of $`U`$. So $`T=\overline{\langle y^jxy^{-j}:0\le j<m\rangle}`$ has rank $`m`$ and infinite index in $`F`$. Since $`N`$ is normal in $`V`$, we have $`T\le N\le C`$. By Lemma 1 there is $`g\in B`$ with $`gTg^{-1}=Y`$. Then $`Y\le gCg^{-1}`$, and $`C\cap gCg^{-1}`$ has finite index in $`gCg^{-1}`$. This proves the claim.

*Conclusion.* The group $`N\cap U`$ is normal in $`U`$ and contains $`x`$, and $`Y`$ is compact, so $`U=(N\cap U)Y`$. Since $`N\cap U\le C`$, every coset of $`C\cap U`$ in $`U`$ of the form $`(C\cap U)u`$ contains an element of $`Y`$. Hence $`[U:C\cap U]\le[Y:C\cap Y]<\infty`$. A closed subgroup of finite index is open, so $`C`$ is open in $`F`$. $`\square`$

## 4. The two topologies meet

From now on $`\psi:A\to B`$ is an isomorphism of abstract groups, with $`A=\mathrm{Comm}(E)`$ and $`B=\mathrm{Comm}(F)`$. The facts and lemmas above also hold for $`E`$, $`A`$ and the prime $`q`$. The subgroup $`\psi(E)`$ is commensurated in $`B`$, because $`E`$ is commensurated in $`A`$.

**Lemma 3.** $`F\cap\psi(E)\ne1`$.

*Proof.* Pick $`1\ne x\in F`$. By Lemma 1 there is $`t\in B`$ with $`txt^{-1}=x^p`$.

*The element $`x`$ normalizes a subgroup commensurable with $`\psi(E)`$.* This is an argument from [Proposition 10.5](https://arxiv.org/pdf/2507.04120v3#page=42) of Barnea et al. Let $`G`$ be the Schlichting completion of $`B`$ with respect to $`\psi(E)`$, which is the closure of the image $`\pi(B)`$ of $`B`$ in the group of permutations of $`B/\psi(E)`$. It is a totally disconnected locally compact group. The stabilizer of the base point is a compact open subgroup whose preimage in $`B`$ is $`\psi(E)`$. For every $`k`$ the element $`x_k=t^{-k}xt^k`$ satisfies $`x_k^{p^k}=x`$. The scale function $`s`$ of [Willis](https://doi.org/10.1007/BF01450491) takes positive integer values and satisfies $`s(g^n)=s(g)^n`$. So $`s(\pi(x))`$ is a $`p^k`$-th power for every $`k`$, and it equals 1. The same holds for $`x^{-1}`$. An element $`g`$ with $`s(g)=s(g^{-1})=1`$ normalizes a compact open subgroup, so $`\pi(x)`$ normalizes a compact open subgroup of $`G`$. Its preimage $`H`$ in $`B`$ is normalized by $`x`$ and commensurable with $`\psi(E)`$.

*A subgroup of $`E`$.* Put $`z=\psi^{-1}(x)`$ and $`L=\psi^{-1}(H)`$. Then $`z`$ normalizes $`L`$, and $`R=L\cap E`$ has finite index in $`L`$ and in $`E`$. By Serre's theorem finite-index subgroups of finitely generated pro-$`q`$ groups are open. So $`R`$ is open in $`E`$ and has only finitely many subgroups of a given finite index. It follows that $`L`$ has only finitely many subgroups $`S`$ of index at most $`[L:R]`$, because $`S\cap R`$ has bounded index in $`R`$ and $`S`$ is a union of cosets of $`S\cap R`$ in $`L`$, whose number is bounded. Let $`R_0`$ be the intersection of these subgroups $`S`$. It has finite index in $`L`$, it lies in $`R`$, and $`z`$ normalizes it. So $`R_0`$ is an open subgroup of $`E`$.

*Conclusion.* Suppose that $`F\cap\psi(E)=1`$. Let $`h\in\psi(R_0)`$. Since $`F\cap h^{-1}Fh`$ has finite index in $`F`$, there is $`n\ge1`$ with $`hx^nh^{-1}\in F`$. Then $`hx^nh^{-1}x^{-n}`$ lies in $`F`$. It also lies in $`\psi(R_0)`$, because $`x`$ normalizes $`\psi(R_0)`$. So it is trivial. Thus every $`r\in R_0`$ commutes with $`z^n`$ for some $`n=n(r)\ge1`$. Let $`r_1,\dots,r_s`$ generate $`R_0`$ topologically and let $`n`$ be the product of the $`n(r_i)`$. Then $`z^n`$ centralizes $`r_1,\dots,r_s`$ and therefore $`R_0`$. By fact 4, $`z^n=1`$. So $`x^n=1`$, which contradicts fact 1. $`\square`$

Put
```math
\Lambda_E=E\cap\psi^{-1}(F),\qquad \Lambda_F=\psi(\Lambda_E)=F\cap\psi(E).
```
These groups are nontrivial by Lemma 3. They are commensurated in $`A`$ and $`B`$ respectively, as intersections of two commensurated subgroups. Conjugation by an element of $`A`$ is a homeomorphism, and the closure of a subgroup of finite index has finite index in the closure. So $`\overline{\Lambda_E}`$ is commensurated in $`A`$, and in the same way $`\overline{\Lambda_F}`$ is commensurated in $`B`$. By Lemma 2, $`\overline{\Lambda_E}`$ is open in $`E`$ and $`\overline{\Lambda_F}`$ is open in $`F`$.

## 5. The graph

Let
```math
\Delta=\{(x,\psi(x)):x\in\Lambda_E\}\le E\times F
```
and let $`\overline\Delta`$ be its closure in $`E\times F`$. It is a compact group whose projections are $`\overline{\Lambda_E}`$ and $`\overline{\Lambda_F}`$. Put
```math
N_E=\{x\in E:(x,1)\in\overline\Delta\},\qquad N_F=\{y\in F:(1,y)\in\overline\Delta\}.
```
These are closed subgroups, normal in $`\overline{\Lambda_E}`$ and $`\overline{\Lambda_F}`$, and
```math
\overline{\Lambda_E}/N_E\cong\overline\Delta/(N_E\times N_F)\cong\overline{\Lambda_F}/N_F.\tag{1}
```

**Lemma 4.** Each of $`N_E`$ and $`N_F`$ is trivial or open. Either both are trivial or both are open.

*Proof.* Let $`g\in A`$ and $`h=\psi(g)`$. The group $`\Lambda'=\Lambda_E\cap g^{-1}\Lambda_Eg`$ has finite index in $`\Lambda_E`$. Let $`\Delta'\le\Delta`$ be its graph. If $`x\in\Lambda'`$ then $`gxg^{-1}\in\Lambda_E`$ and $`\psi(gxg^{-1})=h\psi(x)h^{-1}`$, so $`(g,h)\Delta'(g,h)^{-1}\le\Delta`$. Hence $`(g,h)\overline{\Delta'}(g,h)^{-1}\le\overline\Delta`$. Let $`N'=\{x\in E:(x,1)\in\overline{\Delta'}\}`$. Since $`\overline{\Delta'}`$ has finite index in $`\overline\Delta`$, the group $`N'`$ has finite index in $`N_E`$. Also $`gN'g^{-1}\le N_E`$. So $`N_E\cap gN_Eg^{-1}`$ has finite index in $`gN_Eg^{-1}`$. This holds for every $`g\in A`$, so applying it to $`g^{-1}`$ shows that $`N_E`$ is commensurated in $`A`$. By Lemma 2, $`N_E`$ is trivial or open. The same argument works for $`N_F`$. The groups $`\overline{\Lambda_E}`$ and $`\overline{\Lambda_F}`$ are infinite, so by (1) one of $`N_E,N_F`$ is of finite index in them exactly when the other is. $`\square`$

**Lemma 5.** $`N_E`$ and $`N_F`$ are trivial.

*Proof.* Otherwise both are open. Then $`N_E\times N_F`$ is an open subset of $`E\times F`$ contained in $`\overline\Delta`$, so $`\Delta`$ is dense in it. Let $`m`$ be the rank of the free pro-$`q`$ group $`N_E`$ and let $`a_1,\dots,a_m`$ be a basis of it. By fact 1 there is an open subgroup $`K\le N_F`$ of rank greater than $`m`$. For each $`i`$ the set $`a_i\Phi(N_E)\times K`$ is open and nonempty, so there is $`x_i\in\Lambda_E`$ with
```math
x_i\in a_i\Phi(N_E),\qquad \psi(x_i)\in K .
```
The elements $`x_1,\dots,x_m`$ generate $`N_E`$ topologically, because they generate it modulo its Frattini subgroup. An element of $`A`$ that commutes with all $`x_i`$ centralizes the open subgroup $`N_E`$ of $`E`$, so it is trivial by fact 4.

Let $`C`$ be the closed subgroup of $`K`$ generated by $`\psi(x_1),\dots,\psi(x_m)`$. An open subgroup of $`K`$ has rank at least that of $`K`$, which is greater than $`m`$. So $`C`$ is not open in $`K`$, and it has infinite index in $`F`$. By fact 5 there is a nontrivial element of $`B`$ that commutes with all $`\psi(x_i)`$. Its image under $`\psi^{-1}`$ is a nontrivial element of $`A`$ that commutes with all $`x_i`$. This is a contradiction. $`\square`$

*Proof of the Theorem.* By Lemma 5 both projections of the compact group $`\overline\Delta`$ are injective. So $`\overline\Delta`$ is the graph of an isomorphism of topological groups $`\varphi:E_1\to F_1`$, where $`E_1=\overline{\Lambda_E}`$ and $`F_1=\overline{\Lambda_F}`$ are open, and $`\varphi=\psi`$ on $`\Lambda_E`$. A nontrivial profinite group is not both pro-$`q`$ and pro-$`p`$ for $`p\ne q`$, so $`p=q`$.

Let $`g\in A`$, let $`h=\psi(g)`$, and let $`\Lambda'=\Lambda_E\cap g^{-1}\Lambda_Eg`$. For $`x\in\Lambda'`$ we have
```math
h\varphi(x)h^{-1}=\psi(gxg^{-1})=\varphi(gxg^{-1}).
```
The closure $`O`$ of $`\Lambda'`$ has finite index in $`E_1`$, so it is open, and $`gOg^{-1}\le E_1`$. Both sides are continuous in $`x`$, so the equation holds for all $`x\in O`$. The element $`\varphi g\varphi^{-1}`$ of $`B`$ satisfies the same equation in place of $`h`$. Hence $`h^{-1}\varphi g\varphi^{-1}`$ centralizes the open subgroup $`\varphi(O)`$ of $`F`$, and by fact 4 it is trivial. So $`\psi(g)=\varphi g\varphi^{-1}`$. This map is a homeomorphism, because it restricts to $`\varphi`$ on the open subgroup $`E_1`$. $`\square`$
