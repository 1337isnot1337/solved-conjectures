# Commensurators of hereditarily just infinite profinite groups

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

This answers Questions 4, 5 and 6 of Barnea, Ershov and Weigel, [*Abstract commensurators of profinite groups*, page 22](https://arxiv.org/pdf/0810.2060#page=22).

## 1. The questions

A profinite group is *hereditarily just infinite* if it is infinite and every nontrivial closed normal subgroup of each open subgroup is open. Let $`G`$ be such a group, and suppose that no nontrivial element of $`G`$ centralizes an open subgroup. By [Proposition 5.1](https://arxiv.org/pdf/0810.2060#page=20) of the paper this holds if $`G`$ is not virtually cyclic. The commensurator $`\mathrm{Comm}(G)`$ consists of the isomorphisms between open subgroups of $`G`$, where two of them are equal if they agree on a smaller open subgroup. The group $`G`$ embeds in it by conjugation. We give $`\mathrm{Comm}(G)`$ the topology in which $`G`$ is an open subgroup with its own topology. It is a totally disconnected locally compact group. For such a group $`L`$ let $`\mathrm{Onc}(L)`$ be the intersection of all open normal subgroups of $`L`$. Put $`C=\mathrm{Comm}(G)`$. By [Theorem 5.4](https://arxiv.org/pdf/0810.2060#page=21) of the paper exactly one of the following holds.

* $`\mathrm{Onc}(C)=1`$. Then $`G`$ has *pro-discrete type*.
* $`\mathrm{Onc}(C)`$ is open and topologically simple. Then $`G`$ has *simple type*.
* $`\mathrm{Onc}(C)\ne1`$ and $`\mathrm{Onc}(\mathrm{Onc}(C))=1`$. Then $`G`$ has *mysterious type*.

An *envelope* of $`G`$ is a totally disconnected locally compact group with an open subgroup that is identified with $`G`$. A topologically simple envelope $`L`$ is an open subgroup of $`C`$ in a natural way, and if there is one then $`G`$ has simple type ([Proposition 5.5](https://arxiv.org/pdf/0810.2060#page=22)). The questions are as follows.

* **Question 4.** Is there a hereditarily just infinite profinite group of mysterious type?
* **Question 5.** Let $`G`$ be a hereditarily just infinite profinite group of simple type. Is $`G`$ of isotropic Lie type, which means that it is an open compact subgroup of an isotropic simple algebraic group over a local field?
* **Question 6.** Let $`G`$ be a hereditarily just infinite profinite group of simple type. Does every topologically simple envelope of $`G`$ coincide with $`\mathrm{Onc}(C)`$?

**Theorem 1.** There is a hereditarily just infinite profinite group of simple type that is not virtually pro-$`p`$ for any prime $`p`$ and has two topologically simple envelopes $`M\subsetneq M'`$, where $`M`$ is an open subgroup of $`M'`$.

**Theorem 2.** There is a hereditarily just infinite profinite group of mysterious type.

A group of Lie type is virtually pro-$`p`$ for some $`p`$. In Theorem 1 the groups $`M`$ and $`M'`$ are different open subgroups of $`C`$, so they are not both equal to $`\mathrm{Onc}(C)`$. So the answers are yes to Question 4 and no to Questions 5 and 6. The envelopes constructed here are increasing unions of compact open subgroups. They are not compactly generated, so the variants of Questions 5 and 6 for compactly generated envelopes stay open, and so do the variants for pro-$`p`$ groups.

In 2021 Reid noted, after [Theorem 1.5 of a later paper](https://arxiv.org/pdf/2107.05329#page=3), that Question 4 was still open, also for groups $`L`$ with a hereditarily just infinite compact open subgroup and trivial quasi-centre in place of $`\mathrm{Comm}(G)`$. Theorem 2 answers this too. His Theorem 1.12 restricts such groups if they are compactly generated.

## 2. Towers

A *tower* consists of the following data for $`j\ge0`$: a finite group $`P_j\ne1`$, a finite nonabelian simple group $`S_j`$, a finite set $`Y_j`$ on which $`P_j`$ acts faithfully, and an injective homomorphism $`\iota_j:E_j\to P_{j+1}`$, where
```math
T_j=S_j^{Y_j},\qquad E_j=T_j\rtimes P_j .
```
Here $`P_j`$ permutes the coordinates. For $`y\in Y_j`$ let $`S_{j,y}\le T_j`$ be the factor with index $`y`$. We require:

* (A) for every $`y\in Y_j`$ the group $`\iota_j(S_{j,y})`$ has no fixed point in $`Y_{j+1}`$.

*The groups $`M_i`$ and $`B_i`$.* Fix $`i\ge0`$. Let $`P_{i,i}=P_i`$ and $`P_{i,j+1}=\iota_j(T_j\rtimes P_{i,j})\le P_{j+1}`$ for $`j\ge i`$. There are surjections $`P_{i,j+1}\to P_{i,j}`$ with kernel $`\iota_j(T_j)`$. Let $`M_i`$ be the inverse limit of the groups $`P_{i,j}`$, let $`\sigma_j:M_i\to P_{i,j}\le P_j`$ be the projections for $`j\ge i`$, and let $`B_i`$ be the kernel of $`\sigma_i:M_i\to P_i`$.

We have $`P_{i,i+1}=\iota_i(E_i)\le P_{i+1}=P_{i+1,i+1}`$ and hence $`P_{i,j}\le P_{i+1,j}`$ for all $`j\ge i+1`$, compatibly with the projections. So $`M_i`$ is an open subgroup of $`M_{i+1}`$, namely the preimage of $`\iota_i(E_i)`$ under $`\sigma_{i+1}`$. In $`M_{i+1}`$ the subgroup $`B_{i+1}`$ is the kernel of $`\sigma_{i+1}`$, so $`B_{i+1}\le B_i`$, and $`\sigma_{i+1}`$ gives $`B_i/B_{i+1}\cong T_i`$. Let
```math
M=\bigcup_{i\ge0}M_i
```
with the topology in which the profinite groups $`M_i`$ are open. This is a totally disconnected locally compact group. The groups $`B_m`$ form a basis of neighbourhoods of 1, and $`\sigma_j`$ is defined on $`M_j`$, which contains $`M_i`$ for $`i\le j`$. An element $`g\in M_j`$ acts by conjugation on $`B_j/B_{j+1}\cong T_j=S_j^{Y_j}`$ and permutes the factors in the same way as $`\sigma_j(g)`$ permutes $`Y_j`$, because modulo $`B_{j+1}`$ it lies in $`E_j=T_j\rtimes P_j`$ and $`T_j`$ fixes all factors.

**Lemma 1.** Let $`O`$ be an open subgroup of some $`M_i`$ and let $`N\ne1`$ be a closed normal subgroup of $`O`$. Then $`N`$ is open. In particular all compact open subgroups of $`M`$ are hereditarily just infinite. No nontrivial element of $`M`$ centralizes an open subgroup of $`M`$.

*Proof.* Choose $`m\ge i`$ with $`B_m\le O`$ and $`\sigma_m(N)\ne1`$. Let $`j\ge m`$, and let $`N_{j}`$ be the image of $`N\cap M_j=N`$ in $`M_j/B_{j+1}=T_j\rtimes P_j`$. It is normalized by $`T_j=B_j/B_{j+1}`$. Suppose that $`g\in N_j`$ moves a point $`y\in Y_j`$ to another point. For $`a,b\in S_{j,y}`$ the element $`aga^{-1}g^{-1}\in N_j`$ is the product of $`a\in S_{j,y}`$ and an element of $`S_{j,gy}`$. Its commutator with $`b`$ is $`[b,a]`$, and it lies in $`N_j`$. So $`N_j`$ contains the commutator subgroup $`S_{j,y}`$ of $`S_{j,y}`$.

Let first $`j=m`$. Since $`\sigma_m(N)\ne1`$ and $`P_m`$ acts faithfully on $`Y_m`$, some element of $`N_m`$ moves a point, and so $`N_m\ge S_{m,y}`$ for some $`y`$. Now suppose that $`N_j\ge S_{j,y}`$ for some $`j\ge m`$ and some $`y`$. By (A) every point of $`Y_{j+1}`$ is moved by an element of $`\iota_j(S_{j,y})\le\sigma_{j+1}(N)`$. So $`N_{j+1}`$ contains all factors of $`T_{j+1}`$, and $`N_{j+1}\ge T_{j+1}`$. By induction $`N_{j}\ge T_{j}`$ for all $`j\gt m`$. This means $`NB_{j+1}\ge B_j`$ for all $`j\gt m`$. Since $`N`$ is closed, $`N\ge B_{m+1}`$. So $`N`$ is open.

If $`g\in M_i`$ centralizes $`B_j`$ with $`j\ge i`$, then $`g`$ centralizes $`B_l/B_{l+1}\cong T_l`$ for all $`l\ge j`$. So $`\sigma_l(g)`$ fixes all points of $`Y_l`$ and $`\sigma_l(g)=1`$ for all $`l\ge j`$. Hence $`g=1`$. $`\square`$

So every compact open subgroup $`G`$ of $`M`$ is hereditarily just infinite and not virtually cyclic, and $`M`$ is an open subgroup of $`\mathrm{Comm}(G)`$.

**Lemma 2.** If all groups $`P_j`$ are simple, then $`M`$ is topologically simple.

*Proof.* Let $`N\ne1`$ be a closed normal subgroup of $`M`$. Then $`N\cap M_i\ne1`$ for some $`i`$, and by Lemma 1 $`N`$ contains some $`B_m`$. Let $`j\gt m`$. Then $`\sigma_j(N\cap M_j)`$ is a normal subgroup of $`P_j`$ that contains $`\sigma_j(B_m)\ne1`$. So it is equal to $`P_j`$. Since $`N`$ contains the kernel $`B_j`$ of $`\sigma_j`$, we get $`N\ge M_j`$. This holds for all $`j\gt m`$, so $`N=M`$. $`\square`$

## 3. Proof of Theorem 1

Let $`S_j`$ be the alternating group of degree 5 for all $`j`$. For a finite set $`X`$ let $`\mathrm{Alt}(X)`$ be its alternating group. We define simple groups $`P_j\lt P'_j=\mathrm{Alt}(Y_j)`$. Let $`P'_0=\mathrm{Alt}(Y_0)`$ with $`|Y_0|=6`$, and let $`P_0`$ be the stabilizer of a point. If $`P_j\lt P'_j`$ are defined, let $`T_j=S_j^{Y_j}`$ and
```math
E'_j=T_j\rtimes P'_j,\qquad E_j=T_j\rtimes P_j\lt E'_j,\qquad Y_{j+1}=E'_j,\qquad P'_{j+1}=\mathrm{Alt}(E'_j).
```
The group $`E'_j`$ is perfect and acts on the set $`E'_j`$ by left multiplication. This gives an injective homomorphism $`\iota'_j:E'_j\to P'_{j+1}`$. Choose a set $`R\ni1`$ of representatives with $`E'_j=\bigsqcup_{\rho\in R}E_j\rho`$. Let $`P_{j+1}`$ be the group of all permutations of $`E'_j`$ of the form $`x\rho\mapsto a(x)\rho`$ for $`x\in E_j`$ and $`\rho\in R`$, where $`a\in\mathrm{Alt}(E_j)`$. It is isomorphic to $`\mathrm{Alt}(E_j)`$, so it is simple and consists of even permutations. It contains $`\iota'_j(E_j)`$, because $`E_j`$ is also perfect. Moreover
```math
\iota'_j(E'_j)\cap P_{j+1}=\iota'_j(E_j).\tag{1}
```
Indeed, if left multiplication by $`e\in E'_j`$ is equal to $`x\rho\mapsto a(x)\rho`$, then $`e=a(1)\in E_j`$.

Both $`(P'_j,S_j,Y_j,\iota'_j)`$ and $`(P_j,S_j,Y_j,\iota'_j|_{E_j})`$ are towers. Condition (A) holds because left multiplication has no fixed points. Let $`M'`$ and $`M`$ be the corresponding groups, with subgroups $`M'_i`$ and $`M_i`$. They have the same subgroups $`B_i`$, and $`M_i`$ is the preimage of $`P_i`$ under $`\sigma_i:M'_i\to P'_i`$. So $`M`$ is an open subgroup of $`M'`$. By Lemma 2 both groups are topologically simple.

*$`M\ne M'`$.* By (1), $`M'_i\cap M_{i+1}=M_i`$: an element $`g`$ of the left side has $`\sigma_{i+1}(g)\in\iota'_i(E'_i)\cap P_{i+1}=\iota'_i(E_i)`$, and so $`g\in M_i`$. By induction on $`j`$ we get $`M'_0\cap M_j=M'_0\cap M'_{j-1}\cap M_j=M'_0\cap M_{j-1}=M_0`$ for $`j\ge1`$. So $`M'_0\cap M=M_0\ne M'_0`$.

Let $`G=B_0`$. It is a hereditarily just infinite profinite group with topologically simple envelopes $`M\subsetneq M'`$. So it has simple type. It is not virtually pro-$`p`$, because $`B_j/B_{j+1}`$ is a direct product of alternating groups for every $`j`$. $`\square`$

## 4. A tower with coordinates

For Theorem 2 we construct a tower in which $`P_j`$ is the wreath product
```math
P_j=D_j\wr\mathrm{Sym}(j+1)=D_j^{\,j+1}\rtimes\mathrm{Sym}(j+1),\qquad D_j=\mathrm{Alt}(\Delta_j),\qquad Y_j=\Delta_j^{\,j+1},
```
with $`|\Delta_j|\ge5`$. The group $`P_j`$ acts on $`Y_j`$ coordinatewise and by permuting the coordinates. This action is faithful. Start with $`|\Delta_0|=5`$.

Suppose that $`\Delta_j`$ is given. Let $`S_j=\mathrm{Alt}(n_j)`$, where $`n_j\ge|Y_j|+3`$ is so large that $`|S_j|\gt|P_j|`$. Choose proper subgroups $`A_y\lt S_j`$ for $`y\in Y_j`$ whose orders are pairwise different, for example alternating groups of degrees between 3 and $`n_j-1`$. Let
```math
H=\prod_{y\in Y_j}A_y\le T_j,\qquad F=E_j/H .
```
Let $`\Delta_{j+1}`$ be the disjoint union of two copies of the $`E_j`$-set $`F`$. The action of $`E_j`$ on $`F`$ is faithful, because every nontrivial normal subgroup of $`E_j`$ that is contained in $`T_j`$ contains some $`S_{j,y}`$, and $`S_{j,y}\not\le H`$. The kernel of the action on $`F`$ lies in $`H\le T_j`$. On two copies of $`F`$ every element acts as an even permutation. So we have an injective homomorphism $`\eta_j:E_j\to D_{j+1}`$. By restriction to the first coordinate subgroup $`D_j\le P_j\le E_j`$ we get an injective homomorphism $`\eta^0_j:D_j\to D_{j+1}`$. Define
```math
\iota_j:E_j\to P_{j+1},\qquad t\,(d_1,\dots,d_{j+1})\,\pi\ \longmapsto\ \big(\eta^0_j(d_1),\dots,\eta^0_j(d_{j+1}),\,\eta_j(t(d_1,\dots,d_{j+1})\pi)\big)\,\pi
```
for $`t\in T_j`$, $`d_z\in D_j`$ and $`\pi\in\mathrm{Sym}(j+1)`$, which acts on the first $`j+1`$ of $`j+2`$ coordinates. This is a homomorphism, since it is composed of the homomorphism $`E_j\to P_j\to D_{j+1}\wr\mathrm{Sym}(j+1)`$ and the homomorphism $`\eta_j`$ into the last coordinate. It is injective.

*Condition (A).* The group $`\iota_j(T_j)`$ acts on $`Y_{j+1}=\Delta_{j+1}^{\,j+2}`$ through the last coordinate. If $`S_{j,y}`$ had a fixed point in $`F`$, it would lie in a conjugate of $`H`$. The conjugates of $`H`$ in $`E_j`$ are products of proper subgroups of the factors, so this is not the case.

So we have a tower. Let $`M,M_i,B_i`$ be the groups of Section 2 and $`G=B_0`$. For $`g\in M_j`$ we write $`\sigma_j(g)=(g_{1},\dots,g_{j+1})\pi`$ with $`g_z\in D_j`$. By the definition of $`\iota_j`$ we have:

* (B) if $`b\in B_m`$ and $`j\ge m`$, then $`\sigma_j(b)`$ has trivial permutation part and its coordinates with numbers $`1,\dots,m+1`$ are trivial;
* (C) if $`b\in B_l`$ and $`j\gt l`$, then the coordinate of $`\sigma_j(b)`$ with number $`l+2`$ is the image under an injective homomorphism $`D_{l+1}\to D_j`$ of $`\eta_l(t)`$, where $`t\in T_l`$ is the image of $`b`$ in $`B_l/B_{l+1}`$.

**Lemma 3.** Let $`m\ge0`$ and let $`\theta`$ be an isomorphism between open subgroups $`U`$ and $`U'`$ of $`B_0`$ that both contain $`B_m`$. Then $`\theta(B_j)=B_j`$ for all $`j\ge m`$.

*Proof.* The numbers $`|S_j|`$ increase, since $`|S_{j+1}|\gt|P_{j+1}|\ge|T_j|`$. Let $`j\ge m`$. The order of $`U/B_j`$ divides $`|P_j|`$, because $`\sigma_j`$ embeds $`B_0/B_j`$ in $`P_j`$. So $`U/B_j`$ has no composition factor $`S_l`$ with $`l\ge j`$. On the other hand, let $`K`$ be an open normal subgroup of $`U`$ such that $`U/K`$ has no such composition factor. All composition factors of the finite group $`B_j/(B_j\cap K)`$ are groups $`S_l`$ with $`l\ge j`$, and it is isomorphic to a normal subgroup of $`U/K`$. So it is trivial and $`B_j\le K`$. Hence $`B_j`$ is the smallest open normal subgroup $`K`$ of $`U`$ such that $`U/K`$ has no composition factor $`S_l`$ with $`l\ge j`$. The same holds for $`U'`$, and $`\theta`$ preserves this property. $`\square`$

Let $`C=\mathrm{Comm}(G)`$. By Lemma 3 every element of $`C`$ is represented by an automorphism of $`B_m`$ for some $`m`$. Two automorphisms of $`B_m`$ that agree on an open subgroup are equal: their quotient $`\theta`$ is trivial on some $`B_j`$, and for $`b\in B_m`$ the element $`b^{-1}\theta(b)`$ centralizes $`B_j`$, so it is trivial by Lemma 1. So $`C`$ is the increasing union of the groups $`\mathrm{Aut}(B_m)`$.

Let $`\theta\in\mathrm{Aut}(B_m)`$ and $`j\ge m`$. By Lemma 3, $`\theta`$ acts on $`B_j/B_{j+1}\cong T_j=S_j^{Y_j}`$ and permutes the factors. Let $`\sigma_j(\theta)`$ be the corresponding permutation of $`Y_j`$. For conjugation by an element $`g\in M_j`$ this is the permutation $`\sigma_j(g)`$.

**Lemma 4.** $`\sigma_j(\theta)\in P_j`$ for all $`\theta\in\mathrm{Aut}(B_m)`$ and $`j\ge m`$.

*Proof.* Let $`\alpha`$ be the automorphism of $`T_j\cong B_j/B_{j+1}`$ induced by $`\theta`$ and let $`\tau`$ be the permutation of $`Y_{j+1}`$ induced by $`\theta`$. Since $`B_j`$ acts on the factors of $`B_{j+1}/B_{j+2}`$ through $`\iota_j(T_j)`$, we have $`\tau(ty)=\alpha(t)\tau(y)`$ for $`t\in T_j`$ and $`y\in Y_{j+1}`$. So $`\alpha`$ maps the stabilizers in $`T_j`$ of the points of $`Y_{j+1}`$ to stabilizers of points. The group $`T_j`$ acts on $`Y_{j+1}`$ through the last coordinate, so these stabilizers are the stabilizers of the points of $`F`$. They are the conjugates of $`H`$ in $`E_j`$.

So $`\alpha(H)`$ is a conjugate of $`H`$. Write it as $`tpHp^{-1}t^{-1}`$ with $`t\in T_j`$ and $`p\in P_j`$. Let $`c=\sigma_j(\theta)`$. For $`y\in Y_j`$ the intersection of $`\alpha(H)`$ with $`S_{j,c(y)}`$ is $`\alpha(A_y)`$, and the intersection of $`tpHp^{-1}t^{-1}`$ with $`S_{j,p(y)}`$ is conjugate to $`A_y`$. Since the orders $`|A_y|`$ are different for different $`y`$, we get $`c=p`$. $`\square`$

## 5. Proof of Theorem 2

For $`j\ge m`$ the map $`\sigma_j:\mathrm{Aut}(B_m)\to P_j=D_j\wr\mathrm{Sym}(j+1)`$ is a homomorphism by Lemma 4. These maps are compatible with the inclusions $`\mathrm{Aut}(B_m)\le\mathrm{Aut}(B_{m+1})`$. So for $`\theta\in C`$ the element $`\sigma_j(\theta)`$ is defined for all large $`j`$. Let $`C_0`$ be the set of all $`\theta\in C`$ such that the permutation part of $`\sigma_j(\theta)`$ is trivial for all large $`j`$. For $`z\ge1`$ let $`C_z`$ be the set of all $`\theta\in C_0`$ such that the coordinate of $`\sigma_j(\theta)`$ with number $`z`$ is trivial for all large $`j`$. Then $`C_0`$ is a normal subgroup of $`C`$ and $`C_z`$ is a normal subgroup of $`C_0`$. By (B), $`B_m\le C_z`$ for $`m\ge z`$. So these subgroups are open.

**Step 1.** *$`\bigcap_{z\ge1}C_z=1`$.* Let $`\theta`$ be in the intersection and let $`\theta\in\mathrm{Aut}(B_m)`$. Let $`l\ge m`$. There is $`j\gt l`$ such that the coordinate of $`\sigma_j(\theta)`$ with number $`l+2`$ and its permutation part are trivial. Let $`b\in B_l`$. Then $`\sigma_j(\theta(b))=\sigma_j(\theta)\sigma_j(b)\sigma_j(\theta)^{-1}`$, because $`\theta(b)`$ acts on $`B_j`$ as $`\theta b\theta^{-1}`$. So $`\sigma_j(\theta(b))`$ and $`\sigma_j(b)`$ have the same coordinate with number $`l+2`$. By (C), $`\theta(b)`$ and $`b`$ have the same image in $`B_l/B_{l+1}`$. So $`\theta`$ acts trivially on $`B_l/B_{l+1}`$ for all $`l\ge m`$. In particular $`\sigma_l(\theta)=1`$ for all $`l\ge m`$. For $`b\in B_m`$ it follows that $`\sigma_l(\theta(b))=\sigma_l(b)`$ for all $`l\ge m`$. Hence $`\theta(b)=b`$, and $`\theta=1`$.

**Step 2.** *$`\mathrm{Onc}(C)\ne1`$.* The set $`O_i=\sigma_i^{-1}(D_i^{\,i+1})`$ is an open normal subgroup of $`M_i`$, and $`O_i\le O_{i+1}`$. Let $`N`$ be an open normal subgroup of $`C`$. It contains some $`B_m`$. Let $`i\gt m`$. Then $`\sigma_i(N\cap M_i)`$ is a normal subgroup of $`P_i=D_i\wr\mathrm{Sym}(i+1)`$, and it contains the nontrivial subgroup $`\sigma_i(B_m)`$ of $`D_i^{\,i+1}`$. Since $`D_i`$ is a nonabelian simple group and $`\mathrm{Sym}(i+1)`$ is transitive on the coordinates, it contains $`D_i^{\,i+1}`$. Since $`N`$ contains the kernel $`B_i`$ of $`\sigma_i:M_i\to P_i`$, it contains $`O_i`$. So every open normal subgroup of $`C`$ contains $`\bigcup_iO_i\ne1`$.

**Step 3.** *$`\mathrm{Onc}(\mathrm{Onc}(C))=1`$.* Let $`K=\mathrm{Onc}(C)`$. Then $`K\le C_0`$, because $`C_0`$ is an open normal subgroup of $`C`$. For every $`z`$ the group $`K\cap C_z`$ is an open normal subgroup of $`K`$. By Step 1 their intersection is trivial.

So $`G`$ is a hereditarily just infinite profinite group of mysterious type. $`\square`$
