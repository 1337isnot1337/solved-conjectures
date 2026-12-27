# Minimal actions with uniformly positive mean dimension

## 1. Statement

Let $`\Gamma`$ be a countably infinite group with identity $`e`$. For a compact metric space $`A`$ let $`\Gamma`$ act on $`A^\Gamma`$ by $`(gy)(h)=y(g^{-1}h)`$. So $`(g^{-1}y)(s)=y(gs)`$, and we call $`(g^{-1}y)|_S`$ the pattern of $`y`$ on $`gS`$.

A *standard* open cover of a compact metrizable space $`X`$ is an open cover $`\{U_0,U_1\}`$ in which neither set is dense. For a finite open cover $`\mathcal U`$ let $`D(\mathcal U)`$ be the minimum of $`\max_x|\{V\in\mathcal V:x\in V\}|-1`$ over all finite open covers $`\mathcal V`$ that refine $`\mathcal U`$. If $`\Gamma`$ is amenable and acts on $`X`$, the mean dimension of $`\mathcal U`$ is $`\lim_nD(\bigvee_{s\in F_n}s^{-1}\mathcal U)/|F_n|`$ for a Følner sequence $`(F_n)`$. The action has *uniformly positive mean dimension* if every standard open cover of $`X`$ has positive mean dimension.

**Theorem 1.** Let $`\Gamma`$ be a countably infinite group. There is a closed invariant set $`X\subset[0,1]^\Gamma`$ with more than one point such that the action on $`X`$ is minimal and the following holds. For any two points $`x^0\ne x^1`$ of $`X`$ and open sets $`O_0\ni x^0`$, $`O_1\ni x^1`$ of $`X`$ there is $`q>0`$ such that every finite $`F\subset\Gamma`$ contains a set $`J`$ with $`|J|\ge q|F|`$ and a continuous map $`\Phi:[0,1]^J\to X`$ with

```math
h^{-1}\Phi(t)\in O_0\ \text{ if } t_h=0,\qquad h^{-1}\Phi(t)\in O_1\ \text{ if } t_h=1\qquad(h\in J,\ t\in[0,1]^J). \tag{1}
```

**Corollary 2.** Every countably infinite amenable group has a minimal action on a space with more than one point that has uniformly positive mean dimension.

This answers Question 4.48 of F. García-Ramos and H. Li, [Local entropy theory and applications](https://arxiv.org/abs/2401.10012): *Given $`\Gamma`$ amenable, does there exist a non-trivial minimal action $`\Gamma\curvearrowright X`$ with uniform positive mean dimension?* The group has to be infinite. A minimal action of a finite group is an action on a finite set, and there all mean dimensions are $`0`$.

*Proof of Corollary 2 from Theorem 1.* Let $`\mathcal U=\{U_0,U_1\}`$ be a standard open cover of $`X`$. The sets $`O_i=\mathrm{int}(X\setminus U_i)`$ are open, nonempty and disjoint. Choose $`x^i\in O_i`$ and take $`q`$ from Theorem 1. Let $`F\subset\Gamma`$ be finite and nonempty, and let $`J\subset F`$ and $`\Phi`$ be as in the theorem. Let $`\mathcal V`$ be a finite open cover that refines $`\bigvee_{h\in F}h\,\mathcal U`$. The sets $`\Phi^{-1}(V)`$, $`V\in\mathcal V`$, form an open cover of the cube $`[0,1]^J`$. Let $`V\in\mathcal V`$ and $`h\in J`$. There is $`i`$ with $`V\subset hU_i`$. If $`\Phi(t)\in V`$, then $`h^{-1}\Phi(t)\in U_i`$, so $`h^{-1}\Phi(t)\notin O_i`$ and hence $`t_h\ne i`$ by (1). So no set $`\Phi^{-1}(V)`$ meets two opposite faces of the cube. By Lebesgue’s covering theorem some point of the cube lies in at least $`|J|+1`$ of these sets. Hence

```math
D\Bigl(\bigvee_{h\in F}h\,\mathcal U\Bigr)\ge|J|\ge q|F|\qquad\text{for every nonempty finite }F\subset\Gamma .
```

With $`F=F_n^{-1}`$ this shows that the mean dimension of $`\mathcal U`$ is at least $`q`$. ∎

The rest of the text proves Theorem 1. Products of subsets of $`\Gamma`$ are $`ST=\{st\}`$, and $`S^{-1}=\{s^{-1}\}`$. Statements about sets $`gS`$ and $`hS`$ being disjoint for all $`g\ne h`$ in some set are abbreviated by saying that these translates of $`S`$ are disjoint.

## 2. Three properties

Let $`K=[0,1]`$. For $`n\ge0`$ let $`A_n=K\times\{0,1\}^n`$. We write the points of $`A_n^\Gamma`$ as $`y=(x,c_1,\dots,c_n)`$ with $`x\in K^\Gamma`$ and sets $`c_i\subset\Gamma`$, and put $`\pi(y)=x`$. The group acts on the sets by left multiplication. Let $`Y\subset A_n^\Gamma`$ be nonempty, closed and invariant. Two points *agree off* $`T\subset\Gamma`$ if they have the same values (in all coordinates of $`A_n`$) at all places of $`\Gamma\setminus T`$. We consider three properties, with finite subsets $`W,M,N`$ of $`\Gamma`$ that contain $`e`$, and $`M=M^{-1}`$.

**(W)** There is a closed set $`\mathcal P\subset A_n^W`$ such that $`y\in Y`$ if and only if $`(g^{-1}y)|_W\in\mathcal P`$ for all $`g\in\Gamma`$.

**(M)** For all $`y,y'\in Y`$ and every $`R\subset\Gamma`$ there is $`y''\in Y`$ with $`y''=y`$ on $`R`$ and $`y''=y'`$ off $`RM`$.

**(N)** For every $`R\subset\Gamma`$, any two points $`y,y'\in Y`$ that agree off $`R`$ are linked in $`Y`$ off $`RN`$.

Here $`y,y'`$ are *linked* in $`Y`$ off $`T`$ if there are finitely many continuous maps $`\eta_1,\dots,\eta_r:[0,1]\to Y`$ with $`\eta_1(0)=y`$, $`\eta_r(1)=y'`$ and $`\pi(\eta_i(1))=\pi(\eta_{i+1}(0))`$ for $`i<r`$ such that every point $`\eta_i(t)`$ agrees with $`y`$ off $`T`$. So $`\pi\circ\eta_1,\dots,\pi\circ\eta_r`$ join to a path in $`\pi(Y)`$ from $`\pi(y)`$ to $`\pi(y')`$, while the sets $`c_i`$ may jump at the times where two pieces meet. Links can be reversed and joined, and a larger $`T`$ is allowed. If a property holds with some finite set, it holds with every larger one (symmetric in the case of $`M`$).

**Lemma 3.** Suppose $`Y`$ has (M). Let $`y'\in Y`$, let $`R_1,R_2,\dots`$ be finitely or countably many subsets of $`\Gamma`$ with $`R_iM\cap R_j=\emptyset`$ for $`i\ne j`$, and let $`y_i\in Y`$. Then there is $`z\in Y`$ with $`z=y_i`$ on $`R_i`$ for all $`i`$ and $`z=y'`$ off $`\bigcup_iR_iM`$.

*Proof.* Let $`z_0=y'`$, and let $`z_k\in Y`$ be equal to $`y_k`$ on $`R_k`$ and to $`z_{k-1}`$ off $`R_kM`$. Then $`z_k=y_i`$ on $`R_i`$ for $`i\le k`$, and $`z_k=y'`$ off $`\bigcup_iR_iM`$. Take a limit point of $`(z_k)`$ if there are infinitely many sets. ∎

As $`M=M^{-1}`$, the conditions $`R_iM\cap R_j=\emptyset`$ and $`R_i\cap R_jM=\emptyset`$ are equivalent.

**Example.** $`Y_0=K^\Gamma`$ has (W), (M), (N) with $`W=M=N=\{e\}`$. For (N) use the path $`(1-t)y+ty'`$.

## 3. Adding a marker set

Let $`Y\subset A_n^\Gamma`$ be nonempty, closed and invariant with (W), (M), (N). Let $`z^*\in Y`$ and let $`S\ni e`$ be a finite subset of $`\Gamma`$. For finite sets $`D,E\ni e`$ let $`Y'=Y'(Y,z^*,S,D,E)`$ be the set of all $`(y,c)`$ with $`y\in Y`$ and $`c\subset\Gamma`$ such that

* the sets $`gD`$, $`g\in c`$, are pairwise disjoint,
* $`gE\cap c\ne\emptyset`$ for every $`g\in\Gamma`$,
* $`y(gs)=z^*(s)`$ for all $`g\in c`$ and $`s\in S`$.

We call $`c`$ *legal* if it has the first two properties. The set $`Y'\subset A_{n+1}^\Gamma`$ is closed and invariant, and $`\pi(Y')\subset\pi(Y)`$. We choose the sets as follows.

```math
S^+=SN^{-1},\qquad Q=S\,(S^+MN)^{-1},\qquad e\in B_1\subset\Gamma\ \text{finite with}\ |B_1|>2|Q|, \tag{2}
```

```math
D\supset S^+M\cup QB_1^{-1},\qquad D_1=B_1D,\qquad E\supset D_1D_1^{-1}B_1 . \tag{3}
```

Here $`\Gamma`$ has to be infinite. All sets contain $`e`$, so $`S\subset S^+`$, $`S\subset Q`$, $`D\subset D_1`$ and $`DD^{-1}\subset D_1D_1^{-1}\subset E`$. The sets $`S^+,Q,B_1`$ do not depend on $`D`$, and $`D`$ may be as large as we like.

**Proposition 4.** With (2) and (3), $`Y'`$ is nonempty and has the properties (W), (M), (N) with finite sets $`W'\supset W`$, $`M'\supset M`$, $`N'\supset N`$.

*Proof.* **Nonempty.** Let $`c`$ be a maximal subset of $`\Gamma`$ for which the sets $`hD_1`$, $`h\in c`$, are pairwise disjoint. For every $`g`$ there is $`h\in c`$ with $`gD_1\cap hD_1\ne\emptyset`$, so $`h\in gD_1D_1^{-1}\subset gE`$. So $`c`$ is legal. Since $`D\supset SM`$, the sets $`R_h=hS`$, $`h\in c`$, satisfy $`R_hM\cap R_{h'}=\emptyset`$ for $`h\ne h'`$. By Lemma 3 there is $`y\in Y`$ that equals $`hz^*`$ on $`hS`$ for all $`h\in c`$, and $`(y,c)\in Y'`$.

**(W).** The three conditions concern windows $`gDD^{-1}`$, $`gE`$ and $`gS`$. So (W) holds with $`W'=W\cup DD^{-1}\cup E\cup S`$.

**(M).** Let $`(y,c),(y',c')\in Y'`$ and $`R\subset\Gamma`$. Put $`B_0=MS^{-1}`$, $`B=B_0E`$, $`B'=BDD^{-1}`$, and let $`B''`$ be a finite set that contains $`M`$, $`BSM`$ and $`B'E^{-1}SM`$. As all sets contain $`e`$, we have $`B_0\subset B\subset B'\subset B''`$ and $`B'E^{-1}\subset B''`$. Let

```math
P_1=c\cap RB,\qquad P_2=c'\setminus RB',\qquad P=P_1\cup P_2,\qquad Z=\{g\in\Gamma:gE\cap P=\emptyset\},
```

let $`H`$ be a maximal subset of $`Z`$ for which the sets $`hD`$, $`h\in H`$, are pairwise disjoint, and put $`c''=P\cup H`$.

*The set $`c''`$ is legal.* If $`g\in P_1`$, $`h\in P_2`$ and $`gD\cap hD\ne\emptyset`$, then $`h\in gDD^{-1}\subset RB'`$, a contradiction. If $`h\in H`$, $`g\in P`$ and $`gD\cap hD\ne\emptyset`$, then $`g\in hDD^{-1}\subset hE`$, against $`h\in Z`$. So the sets $`gD`$, $`g\in c''`$, are pairwise disjoint. Let $`g\in\Gamma`$. If $`g\notin Z`$, then $`gE`$ meets $`P`$. If $`g\in Z`$, then by maximality there is $`h\in H`$ with $`gD\cap hD\ne\emptyset`$, and $`h\in gDD^{-1}\subset gE`$.

*Position of $`H`$.* Let $`h\in H`$. If $`h\in RB_0`$, then $`hE\subset RB`$, and since $`hE`$ meets $`c`$, it meets $`P_1`$, a contradiction. So $`h\notin RB_0`$. The set $`hE`$ contains a point $`g\in c'`$. As $`g\notin P_2`$, we have $`g\in RB'`$. So $`h\in RB'E^{-1}`$.

Now apply Lemma 3 to the following sets and points: $`R\cup P_1S`$ with $`y`$, the set $`(\Gamma\setminus RB'')\cup P_2S`$ with $`y'`$, and $`hS`$ with $`hz^*`$ for each $`h\in H`$. We check that for any two of these sets, one does not meet the other multiplied by $`M`$.

* The sets $`gS`$ with $`g\in c''`$: for $`g\ne h`$ in $`c''`$ we have $`gSM\cap hS=\emptyset`$ because $`SM\subset D`$.
* $`RM\cap hS=\emptyset`$ for $`h\in H`$ and for $`h\in P_2`$, because $`h\notin RB_0=RMS^{-1}`$.
* $`RM\subset RB''`$ and $`P_1SM\subset RBSM\subset RB''`$.
* $`hSM\subset RB'E^{-1}SM\subset RB''`$ for $`h\in H`$.

So there is $`y''\in Y`$ with the prescribed values. On $`gS`$, $`g\in c''`$, it has the pattern of $`z^*`$ on $`S`$, because this is true for $`y`$ at $`g\in P_1\subset c`$ and for $`y'`$ at $`g\in P_2\subset c'`$. So $`(y'',c'')\in Y'`$. On $`R`$ we have $`y''=y`$, and $`c''\cap R=c\cap R`$ because $`R\subset RB`$, $`P_2\cap R=\emptyset`$ and $`H\cap R=\emptyset`$. Off $`RB''`$ we have $`y''=y'`$, and $`c''`$ and $`c'`$ have the same elements there, since $`P_1`$, $`H`$ and $`c'\setminus P_2`$ are contained in $`RB''`$. So (M) holds with $`M'=B''\cup B''^{-1}`$.

**(N).** Let $`(y,c),(y',c')\in Y'`$ agree off $`R`$. Put $`B=NS^{-1}`$ and $`P=c\setminus RB`$. Since $`c`$ and $`c'`$ agree off $`R\subset RB`$, also $`P=c'\setminus RB`$. Let $`Z=\{g:gE\cap P=\emptyset\}`$, and let $`H_0`$ be a maximal subset of $`Z`$ for which the sets $`hD_1`$, $`h\in H_0`$, are pairwise disjoint.

*Moving the new markers away from $`c`$ and $`c'`$.* Let $`h\in H_0`$. If $`hb=gq`$ with $`b\in B_1`$, $`g\in c`$, $`q\in Q`$, then $`h\in gQB_1^{-1}\subset gD`$. As the sets $`gD`$, $`g\in c`$, are pairwise disjoint, this happens for at most one $`g\in c`$. So $`|hB_1\cap cQ|\le|Q|`$, and likewise $`|hB_1\cap c'Q|\le|Q|`$. Since $`|B_1|>2|Q|`$, there is $`b(h)\in B_1`$ with $`hb(h)\notin(c\cup c')Q`$. Let $`H=\{hb(h):h\in H_0\}`$ and $`c''=P\cup H`$. So

```math
H\cap(c\cup c')Q=\emptyset . \tag{4}
```

*The set $`c''`$ is legal.* For $`h\in H_0`$ we have $`hb(h)D\subset hD_1`$, so the sets $`gD`$, $`g\in H`$, are pairwise disjoint. If $`g\in P`$ and $`gD\cap hb(h)D\ne\emptyset`$, then $`g\in hB_1DD^{-1}\subset hD_1D_1^{-1}\subset hE`$, against $`h\in Z`$. Let $`g\in\Gamma`$. If $`g\notin Z`$, then $`gE`$ meets $`P`$. If $`g\in Z`$, there is $`h\in H_0`$ with $`gD_1\cap hD_1\ne\emptyset`$, and $`hb(h)\in gD_1D_1^{-1}B_1\subset gE`$.

*Position of $`H`$.* For $`h\in H_0`$ the set $`hE`$ contains a point $`g\in c`$. As $`g\notin P`$, we have $`g\in RB`$. So $`h\in RBE^{-1}`$ and $`H\subset RBE^{-1}B_1`$.

*Link from $`(y,c)`$ to a point with marker set $`c''`$.* Since $`D\supset S^+M`$, Lemma 3 gives $`y_1\in Y`$ with $`y_1=hz^*`$ on $`hS^+`$ for all $`h\in H`$ and $`y_1=y`$ off $`HS^+M`$. By (N) for $`Y`$, the points $`y`$ and $`y_1`$ are linked in $`Y`$ off $`T_1=HS^+MN`$ by maps $`\eta_1,\dots,\eta_r`$. By (4) and the definition of $`Q`$ we have $`T_1\cap cS=\emptyset`$. So all $`\eta_i(t)`$ agree with $`y`$ on $`cS`$, and $`(\eta_i(t),c)\in Y'`$. Hence $`(y,c)`$ and $`(y_1,c)`$ are linked in $`Y'`$ off $`T_1`$. Next, $`(y_1,c'')\in Y'`$, because $`P\subset c`$ and $`H S\subset HS^+`$. The points $`(y_1,c)`$ and $`(y_1,c'')`$ have the same image under $`\pi`$, so they are linked by two constant maps. They agree off $`RB\cup H`$.

In the same way we get $`y_1'\in Y`$ with $`y_1'=hz^*`$ on $`hS^+`$ for all $`h\in H`$ and $`y_1'=y'`$ off $`HS^+M`$, and links from $`(y',c')`$ to $`(y_1',c')`$ and on to $`(y_1',c'')`$.

*Link from $`(y_1,c'')`$ to $`(y_1',c'')`$.* The points $`y_1`$ and $`y_1'`$ agree on $`HS^+`$, and they agree off $`R\cup HS^+M`$. So they agree off $`R_0=(R\cup HS^+M)\setminus HS^+`$, and by (N) for $`Y`$ they are linked in $`Y`$ off $`R_0N`$. This set does not meet $`c''S`$. To see this, let first $`rn=hs`$ with $`r\in R_0`$, $`n\in N`$, $`h\in H`$, $`s\in S`$. Then $`r=hsn^{-1}\in HS^+`$, a contradiction. Next let $`g\in P`$. Then $`gS\cap RN=\emptyset`$ because $`g\notin RNS^{-1}=RB`$, and $`gS\cap HS^+MN=\emptyset`$ because $`P\subset c`$ and $`T_1\cap cS=\emptyset`$. So all points of the link agree with $`y_1`$ on $`c''S`$, and together with $`c''`$ they lie in $`Y'`$. So $`(y_1,c'')`$ and $`(y_1',c'')`$ are linked in $`Y'`$ off $`R_0N`$.

Joining these links we get a link from $`(y,c)`$ to $`(y',c')`$ in $`Y'`$ off

```math
RB\cup H\cup HS^+MN\cup RN\subset RN',\qquad N'=N\cup B\cup BE^{-1}B_1S^+MN . \qquad ∎
```

## 4. The construction

Fix finite sets $`e\in F_1\subset F_2\subset\cdots`$ with union $`\Gamma`$ and put $`F_0=\{e\}`$. We construct $`Y_n\subset A_n^\Gamma`$ with (W), (M), (N) for finite sets $`W_n,M_n,N_n`$ that increase with $`n`$. Start with $`Y_0=K^\Gamma`$. Let $`Y_n`$ be given and write $`X_n=\pi(Y_n)`$.

*Choice of $`z^*_{n+1}`$ and $`S_{n+1}`$.* The set $`\{x|_{F_{n+1}}:x\in X_n\}\subset K^{F_{n+1}}`$ is compact. Choose $`y^1,\dots,y^r\in Y_n`$ such that every $`x\in X_n`$ satisfies $`|x(f)-\pi(y^i)(f)|\le4^{-n-1}`$ for some $`i`$ and all $`f\in F_{n+1}`$. As $`\Gamma`$ is infinite, there are $`g_1,\dots,g_r\in\Gamma`$ with $`g_iF_{n+1}M_n\cap g_jF_{n+1}=\emptyset`$ for $`i\ne j`$. By Lemma 3 there is $`z^*_{n+1}\in Y_n`$ which equals $`g_iy^i`$ on $`g_iF_{n+1}`$ for all $`i`$. Put $`S_{n+1}=\{e\}\cup\bigcup_ig_iF_{n+1}`$. So

```math
\text{for every }x\in X_n\text{ there is }g\text{ with }gF_{n+1}\subset S_{n+1},\ |\pi(z^*_{n+1})(gf)-x(f)|\le4^{-n-1}\ (f\in F_{n+1}). \tag{5}
```

*Choice of $`D_{n+1}`$ and $`E_{n+1}`$.* Put

```math
G_n=F_nM_nN_n,\qquad \Lambda_n=G_nW_n^{-1},\qquad q_n=|\Lambda_n\Lambda_n^{-1}|^{-1},\qquad V_n=S_{n+1}M_nW_n^{-1}W_nG_n^{-1}.
```

These sets are finite, $`G_n`$ and $`\Lambda_n`$ increase with $`n`$, and $`q_n`$ does not increase. Choose $`D_{n+1}`$ and $`E_{n+1}`$ as in (2) and (3) for $`Y_n,z^*_{n+1},S_{n+1}`$, with a set $`D_{n+1}`$ so large that also

```math
|D_{n+1}|\ge2^{n+2}\,|V_n|/q_n . \tag{6}
```

Let $`Y_{n+1}=Y'(Y_n,z^*_{n+1},S_{n+1},D_{n+1},E_{n+1})`$. By Proposition 4 the construction goes on. We have $`X_{n+1}\subset X_n`$. Let

```math
X=\bigcap_nX_n .
```

This is a nonempty closed invariant subset of $`K^\Gamma`$.

**$`X`$ is minimal.** Let $`x,z\in X`$, let $`F\subset\Gamma`$ be finite and $`\varepsilon>0`$. Choose $`n`$ with $`F\subset F_{n+1}`$ and $`4^{-n-1}\le\varepsilon`$. As $`x\in X_{n+1}`$, there is $`(y,c)\in Y_{n+1}`$ with $`\pi(y)=x`$. The set $`c`$ is not empty. Let $`h\in c`$. Then $`x(hs)=\pi(z^*_{n+1})(s)`$ for $`s\in S_{n+1}`$. By (5) for $`z\in X_n`$ there is $`g`$ with $`|x(hgf)-z(f)|\le\varepsilon`$ for $`f\in F`$. So $`(hg)^{-1}x`$ is $`\varepsilon`$-close to $`z`$ on $`F`$. Hence every orbit is dense in $`X`$.

**$`X`$ has more than one point.** Let $`x\in X`$ and apply (5) with $`n=0`$ to the constant functions $`0`$ and $`1`$ in $`X_0`$. As above, $`x`$ has a value in $`[0,\frac14]`$ and a value in $`[\frac34,1]`$. So $`x`$ is not constant, and some translate of $`x`$ is different from $`x`$.

## 5. Legal sets that rarely meet a given finite set

**Lemma 5.** Let $`c`$ be a random subset of $`\Gamma`$ whose distribution is invariant under left multiplication, and let $`D\subset\Gamma`$ be finite such that almost surely the sets $`gD`$, $`g\in c`$, are pairwise disjoint. Then $`\Pr(g\in c)\le1/|D|`$ for all $`g\in\Gamma`$.

*Proof.* Let $`p=\Pr(g\in c)`$, which does not depend on $`g`$. If $`d^{-1}\in c`$ and $`d'^{-1}\in c`$ for different $`d,d'\in D`$, then $`e\in d^{-1}D\cap d'^{-1}D`$. So the events $`d^{-1}\in c`$, $`d\in D`$, are almost surely pairwise disjoint, and $`|D|p\le1`$. ∎

**Lemma 6.** Let $`D,D_1,E`$ be as in (3), and let $`F,V\subset\Gamma`$ be finite. There is a legal set $`c`$ with $`|F\cap cV|\le|F|\,|V|/|D|`$.

*Proof.* We first construct a random maximal set $`c`$ with pairwise disjoint sets $`gD_1`$, $`g\in c`$, whose distribution is invariant. Call $`g\ne h`$ neighbours if $`gD_1\cap hD_1\ne\emptyset`$. This relation is invariant under left multiplication, and every $`g`$ has fewer than $`m=|D_1D_1^{-1}|`$ neighbours. Let $`\xi_i(g)`$, $`i\ge1`$, $`g\in\Gamma`$, be independent and uniformly distributed on $`[0,1]`$. Let $`C_0=\emptyset`$. Given $`C_{i-1}`$, let $`U_i`$ be the set of all $`g\notin C_{i-1}`$ without a neighbour in $`C_{i-1}`$, and let $`C_i`$ be the union of $`C_{i-1}`$ and all $`g\in U_i`$ with $`\xi_i(g)<\xi_i(h)`$ for all neighbours $`h\in U_i`$ of $`g`$. Two neighbours never both belong to $`C_i`$. Put $`c=\bigcup_iC_i`$. Given $`\xi_1,\dots,\xi_{i-1}`$, a point $`g\in U_i`$ belongs to $`C_i`$ with probability at least $`1/m`$. So almost surely no point belongs to all $`U_i`$, and then $`c`$ is maximal. The distribution of $`c`$ is invariant.

A maximal set $`c`$ is legal, as shown in the first step of the proof of Proposition 4. By Lemma 5 the expected value of $`|F\cap cV|`$ is at most $`\sum_{f\in F}\sum_{v\in V}\Pr(fv^{-1}\in c)\le|F|\,|V|/|D|`$, because $`D\subset D_1`$. So some legal $`c`$ has the required property. ∎

## 6. Cubes in X

Let $`x^0\ne x^1`$ be points of $`X`$ with open sets $`O_i\ni x^i`$ of $`X`$. Choose $`n\ge1`$ such that for $`i=0,1`$ every $`x\in X`$ with $`x=x^i`$ on $`F_n`$ lies in $`O_i`$. We prove Theorem 1 with $`q=q_n/2`$. Write $`G=G_n`$.

*One coordinate.* Choose $`y^i\in Y_n`$ with $`\pi(y^i)=x^i`$, and fix some $`u\in Y_n`$. Let $`h\in\Gamma`$. By (M) there are $`u_h^0,u_h^1\in Y_n`$ with $`u_h^i=hy^i`$ on $`hF_n`$ and $`u_h^i=u`$ off $`hF_nM_n`$. They agree off $`hF_nM_n`$, so by (N) they are linked in $`Y_n`$ off $`hG`$. Joining the images under $`\pi`$ of the pieces of the link we get a continuous path $`\gamma_h:[0,1]\to X_n`$ from $`\pi(u_h^0)`$ to $`\pi(u^1_h)`$, and for every $`t\in[0,1]`$ a point $`w_{h,t}\in Y_n`$ with $`\pi(w_{h,t})=\gamma_h(t)`$ that agrees with $`u`$ off $`hG`$. The point $`w_{h,t}`$ need not depend continuously on $`t`$.

*Notation.* Let $`k\ge n`$, let $`v\in A_k^\Gamma`$, and let $`H\subset\Gamma`$ be a finite set such that the sets $`hG`$, $`h\in H`$, are pairwise disjoint. For $`t\in[0,1]^H`$ let $`v[t]`$ be the point which arises from $`v`$ if for every $`h\in H`$ the coordinates $`(x,c_1,\dots,c_n)`$ at the places of $`hG`$ are replaced by those of $`w_{h,t_h}`$. The coordinates $`c_{n+1},\dots,c_k`$ are not changed.

*All levels.* Let $`F\subset\Gamma`$ be finite and nonempty. Let $`H_n`$ be a maximal subset of $`F`$ for which the sets $`h\Lambda_n`$, $`h\in H_n`$, are pairwise disjoint. Every $`f\in F`$ lies in $`h\Lambda_n\Lambda_n^{-1}`$ for some $`h\in H_n`$, so $`|H_n|\ge q_n|F|`$. For $`k\ge n`$ choose by Lemma 6 a legal set $`c_{k+1}`$ for the parameters $`D_{k+1},E_{k+1}`$ with

```math
|F\cap c_{k+1}V_k|\le|F|\,|V_k|/|D_{k+1}|\le2^{-k-2}q_k|F|\le2^{-k-2}q_n|F| , \tag{7}
```

and put $`H_{k+1}=H_k\setminus c_{k+1}V_k`$. Let $`J=\bigcap_{k\ge n}H_k`$. By (7), $`|J|\ge q_n|F|-\sum_{k\ge n}2^{-k-2}q_n|F|\ge\frac12q_n|F|`$.

**Claim.** For every $`k\ge n`$ there is $`u_k\in Y_k`$ such that $`u_k[t]\in Y_k`$ for every $`H\subset H_k`$ and every $`t\in[0,1]^H`$.

*Proof.* Let $`k=n`$ and $`u_n=u`$. Let $`g\in\Gamma`$. If $`gW_n`$ meets $`hG`$, then $`g\in hGW_n^{-1}=h\Lambda_n`$. So $`gW_n`$ meets $`hG`$ for at most one $`h\in H`$, and $`u[t]`$ agrees on $`gW_n`$ with $`w_{h,t_h}`$ for this $`h`$, or with $`u`$ if there is none. By (W) for $`Y_n`$ we get $`u[t]\in Y_n`$.

Suppose the claim holds for $`k`$, and write $`c=c_{k+1}`$, $`S=S_{k+1}`$, $`z^*=z^*_{k+1}`$. By the choice of $`D_{k+1}`$ the sets $`gS`$, $`g\in c`$, satisfy $`gSM_k\cap g'S=\emptyset`$ for $`g\ne g'`$. By Lemma 3 there is $`v\in Y_k`$ with $`v=gz^*`$ on $`gS`$ for all $`g\in c`$ and $`v=u_k`$ off $`cSM_k`$. So $`u_{k+1}=(v,c)`$ lies in $`Y_{k+1}`$. Let $`H\subset H_{k+1}`$ and $`t\in[0,1]^H`$. Let $`h\in H`$. As $`h\notin cV_k`$ and $`G\subset G_k`$, we have

```math
hG\cap cSM_kW_k^{-1}W_k=\emptyset . \tag{8}
```

So no window $`gW_k`$ meets both $`hG`$ and $`cSM_k`$. If $`gW_k`$ does not meet $`cSM_k`$, then $`v[t]`$ agrees on $`gW_k`$ with $`u_k[t]\in Y_k`$. If $`gW_k`$ meets $`cSM_k`$, then it meets no set $`hG`$ with $`h\in H`$, and $`v[t]`$ agrees on $`gW_k`$ with $`v\in Y_k`$. By (W) for $`Y_k`$ we get $`v[t]\in Y_k`$. By (8) no set $`hG`$ meets $`cS`$, so $`v[t]`$ agrees with $`v`$ on $`cS`$. Hence $`u_{k+1}[t]=(v[t],c)\in Y_{k+1}`$. ∎

*The limit.* For $`k\ge n`$ and $`t\in[0,1]^J`$ let $`x_k(t)=\pi(u_k[t])\in X_k`$. At the places of $`hG`$, $`h\in J`$, it equals $`\gamma_h(t_h)`$, and elsewhere it equals $`\pi(u_k)`$, which does not depend on $`t`$. Choose a sequence of numbers $`k`$ along which $`\pi(u_k)`$ converges to some $`w\in K^\Gamma`$, and let $`\Phi(t)\in K^\Gamma`$ be equal to $`\gamma_h(t_h)`$ on $`hG`$ for $`h\in J`$ and to $`w`$ elsewhere. Then $`x_k(t)\to\Phi(t)`$ along this sequence. The sets $`X_k`$ are closed and decreasing, so $`\Phi(t)\in X`$. The map $`\Phi:[0,1]^J\to X`$ is continuous.

If $`t_h=i\in\{0,1\}`$ for some $`h\in J`$, then on $`hF_n\subset hG`$ the point $`\Phi(t)`$ equals $`\pi(u_h^i)=hx^i`$. So $`h^{-1}\Phi(t)=x^i`$ on $`F_n`$, and $`h^{-1}\Phi(t)\in O_i`$. This is (1), and Theorem 1 is proved. ∎

## 7. Remarks

* The mean dimension of the action on $`X`$ is at most that of $`[0,1]^\Gamma`$, so it lies in $`(0,1]`$.
* Minimal systems with completely positive mean dimension, which means that every non-trivial factor has positive mean dimension, were known. See the remarks after Theorem 4.18 of F. García-Ramos and Y. Gutman, [Local mean dimension theory for sofic group actions](https://arxiv.org/abs/2401.08440), who refer to work of Lindenstrauss (1995) and of Lindenstrauss and Weiss (2000). Uniformly positive mean dimension is stronger.
* Theorem 1 holds for all countably infinite groups. We do not discuss sofic mean dimension here.
