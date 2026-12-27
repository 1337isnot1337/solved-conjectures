# Arcs joining two punctures of a sphere

## 1. Statements

Let $`P`$ be a set of $`n\ge3`$ points of the sphere, the *punctures*, and let $`p\ne q`$ be two of them. An *arc* is a simple arc in $`S^2`$ from $`p`$ to $`q`$ whose interior avoids $`P`$, up to isotopy of $`S^2`$ that fixes $`P`$ pointwise. For two arcs let $`i(X,Y)`$ be the least number of common interior points of representatives. A *$`k`$-system* is a set of arcs with $`i(X,Y)\le k`$ for all members $`X,Y`$. Let $`N_k(n)`$ be the largest size of a $`k`$-system. Representing all members by geodesics of one hyperbolic metric attains all numbers $`i(X,Y)`$ at once [FM, §1.2], so nothing changes if a single drawing is required.

Put $`m=n-2`$. This is the number of punctures other than $`p`$ and $`q`$.

**Theorem 1.** For all $`k\ge0`$ and $`n\ge3`$

```math
N_k(n)\ge\binom{n+k-2}{k+1}.
```

**Theorem 2.** Equality holds in Theorem 1

1. for all $`n\ge3`$ if $`k\le3`$,
2. for all $`k\ge0`$ if $`n\le4`$, where the value for $`n=4`$ is $`k+2`$,
3. for all $`n\ge3`$ if $`k\in\{4,5,6\}`$.

Part 3 uses a finite exact computation, described in Section 9. Parts 1 and 2 do not.

**Theorem 3.** Let $`k`$ be fixed. Then $`N_k(n)=\binom{n+k-2}{k+1}+O_k(n^{k-1})`$. More generally, let $`g\ge0`$ be fixed and let $`N_k(g,n)`$ be the analogous maximum for a closed orientable surface of genus $`g`$ with $`n`$ punctures. Then

```math
N_k(g,n)=\frac{n^{k+1}}{(k+1)!}+O_{k,g}(n^{k}).
```

The cases $`k\le2`$ of Theorem 2 are known: $`k=1`$ is due to Przytycki [P, Theorem 1.7] and $`k=2`$ to Douba [D]. Przytycki proved that the order of magnitude is $`n^{k+1}`$. Equality in Theorem 1 for all $`k`$ and $`n`$ is not proved here. Section 8 reduces it to the inequalities $`a_j(k)\le\binom k{j-1}`$ for $`3\le j\le k-1`$, where $`a_j(k)`$ is defined in Section 4.

## 2. The lower bound

Let $`p,q`$ be the ends of the annulus $`S^2\setminus\{p,q\}=(\mathbb R/\mathbb Z)\times\mathbb R`$, with $`p`$ at height $`-\infty`$, and let the other punctures be $`z_i=(0,i)`$ for $`i=1,\dots,m`$. For $`c\in\mathbb Z^m`$ let $`X_c`$ be the arc $`\{(f(r)\bmod 1,\,r)\}`$, where $`f:\mathbb R\to\mathbb R`$ is continuous, $`f(i)\in(c_i,c_i+1)`$ for $`i=1,\dots,m`$, and $`f`$ is constant below height $`1`$ and above height $`m`$. All choices of $`f`$ give the same arc. Let $`s_i=c_{i+1}-c_i`$ for $`1\le i\le m-1`$. The vector $`s\in\mathbb Z^{m-1}`$ determines the arc, because adding a constant integer to $`f`$ does not change it. Conversely $`s_i`$ is the algebraic number of crossings of $`X_c`$ with the segment from $`z_i`$ to $`z_{i+1}`$, so different vectors $`s`$ give different arcs. Write $`X_s`$ for the arc.

For $`t\in\mathbb Z^{m-1}`$ let $`|t|=\sum|t_i|`$ and let $`\mathrm{sc}(t)`$ be the number of sign changes in the sequence of nonzero entries of $`t`$.

**Lemma 2.1.** If $`t=s-s'\ne0`$, then $`i(X_s,X_{s'})\le|t|-\mathrm{sc}(t)-1`$.

*Proof.* Let $`f,f'`$ be the two functions and $`d_i=c_i-c_i'`$, so $`t_i=d_{i+1}-d_i`$. The arcs meet where $`f-f'`$ is an integer. We may choose $`f(i)-f'(i)=d_i+\varepsilon_i`$, where the $`\varepsilon_i`$ are small and have any prescribed signs, and let $`f-f'`$ be monotone between consecutive heights. If $`t_i>0`$, the number of integers passed between heights $`i`$ and $`i+1`$ is $`t_i+1-[\varepsilon_i>0]-[\varepsilon_{i+1}<0]`$. If $`t_i<0`$, it is $`|t_i|+1-[\varepsilon_i<0]-[\varepsilon_{i+1}>0]`$. If $`t_i=0`$ and $`\varepsilon_i,\varepsilon_{i+1}`$ have the same sign, it is $`0`$. So each nonzero $`t_i`$ asks for the sign of $`t_i`$ at its lower end and for the opposite sign at its upper end, and the number of crossings is $`|t|+\nu`$ minus the number of requests that are met, where $`\nu`$ is the number of nonzero entries. Take $`\varepsilon`$ constant along each block of zero entries of $`t`$. Between two consecutive nonzero entries there are two requests. They agree exactly if the entries have opposite signs, so we can meet two requests at a sign change and one otherwise. The first and the last request can be met too. In total $`2+(\nu-1)+\mathrm{sc}(t)`$ requests are met. $`\square`$

For a sequence $`a`$ of integers let $`\pi(a)`$ and $`\pi'(a)`$ be the numbers of changes from $`+`$ to $`-`$ and from $`-`$ to $`+`$ in its sequence of nonzero signs. Let $`(+,a)`$ and $`(-,a)`$ be $`a`$ preceded by one extra entry with this sign. For $`s\in\mathbb Z^{m-1}`$ put

```math
u(s)=|s|-\pi(s),\qquad w(s)=|s|-\pi(+,s).
```

**Lemma 2.2.** If $`s\neq s'`$, then $`|t|-\mathrm{sc}(t)\le\min\{u(s)+u(s'),\ w(s)+w(s')+1\}`$ for $`t=s-s'`$.

*Proof.* Let $`a=s`$ and $`b=-s'`$, so $`t=a+b`$, $`u(s')=|b|-\pi'(b)`$ and $`w(s')=|b|-\pi'(-,b)`$. If $`a_i`$ and $`b_i`$ have opposite signs for some $`i`$, move both by one unit towards $`0`$. This keeps $`t`$ and lowers $`|a|`$ and $`|b|`$ by $`1`$. The sign sequence of $`a`$ stays the same or loses one letter, and the loss of one letter lowers $`\pi(a)`$ and $`\pi(+,a)`$ by at most $`1`$. The same holds for $`b`$ and $`\pi'`$. So none of $`|a|-\pi(a)`$, $`|a|-\pi(+,a)`$, $`|b|-\pi'(b)`$, $`|b|-\pi'(-,b)`$ increases. After finitely many steps $`a_ib_i\ge0`$ for all $`i`$, and then $`|t|=|a|+|b|`$.

A change from $`+`$ to $`-`$ in $`a`$ occurs between two positions $`i<i'`$ with $`a_i>0>a_{i'}`$. Then $`t_i>0>t_{i'}`$, so $`t`$ has a change from $`+`$ to $`-`$ between $`i`$ and $`i'`$. The intervals $`[i,i']`$ of different changes from $`+`$ to $`-`$ in $`a`$ are disjoint. Hence $`\pi(a)\le\pi(t)`$, and in the same way $`\pi'(b)\le\pi'(t)`$. The sum of the right sides is $`\mathrm{sc}(t)`$, which proves the first bound. With the extra first entries the same argument gives $`\pi(+,a)\le\pi(+,t)`$ and $`\pi'(-,b)\le\pi'(-,t)`$. As $`t\ne0`$, exactly one of $`\pi(+,t)=\pi(t)+1`$ and $`\pi'(-,t)=\pi'(t)+1`$ holds, according to the first nonzero sign of $`t`$, and the other number does not change. So the sum of the right sides is $`\mathrm{sc}(t)+1`$. $`\square`$

*Proof of Theorem 1.* Let $`D=k+1`$. If $`D=2h`$, take all $`X_s`$ with $`u(s)\le h`$. If $`D=2h+1`$, take all $`X_s`$ with $`w(s)\le h`$. By Lemmas 2.1 and 2.2, $`i(X_s,X_{s'})\le D-1=k`$ for all members. To count the members, map $`s`$ to $`x\in\mathbb Z_{\ge0}^{m-1}`$ as follows. Put $`x_i=0`$ if $`s_i=0`$. Otherwise put $`x_i=2|s_i|-1`$ if the sign of $`s_i`$ differs from that of the previous nonzero entry, and $`x_i=2|s_i|`$ if it does not. For the first nonzero entry the previous sign is taken to be $`-`$ if $`D`$ is even and $`+`$ if $`D`$ is odd. This is a bijection $`\mathbb Z^{m-1}\to\mathbb Z_{\ge0}^{m-1}`$, since $`s`$ can be read off from left to right. Let $`S`$ be the number of sign switches, the one at the start included. Then $`\sum x_i=2|s|-S`$. For odd $`D`$ the switches are alternately from $`+`$ to $`-`$ and from $`-`$ to $`+`$, starting with the former, so $`w(s)=|s|-\lceil S/2\rceil=\lfloor\frac12\sum x_i\rfloor`$. For even $`D`$ they start with a switch from $`-`$ to $`+`$, so $`u(s)=|s|-\lfloor S/2\rfloor=\lceil\frac12\sum x_i\rceil`$. In both cases the condition on $`s`$ says $`\sum x_i\le D`$. The number of such $`x`$ is $`\binom{D+m-1}{m-1}=\binom{m+k}{k+1}`$. $`\square`$

## 3. Paths through punctures

Sections 3 and 4 adapt an argument on closed curves from the repository's proof on [non-homotopic multigraphs](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/non-homotopic-multigraph-growth). The case of arcs is simpler, and the proofs are given in full.

### 3.1 Definitions

Let $`\Sigma`$ be a closed orientable surface and $`P'\subset\Sigma`$ a finite set with $`p,q\in P'`$ and $`\chi(\Sigma\setminus P')<0`$. For the sphere this means $`|P'|\ge3`$. For $`J\subset P'\setminus\{p,q\}`$ a *path* through $`J`$ on $`P'`$ is a simple arc $`M`$ in $`\Sigma`$ from $`p`$ to $`q`$ with $`M\cap P'=J\cup\{p,q\}`$, up to isotopy that fixes $`P'`$ pointwise. The components of $`M\setminus P'`$ are its $`|J|+1`$ *pieces*. An arc is a path through $`\emptyset`$.

For $`z\in J`$ the path $`M`$ can be pushed off $`z`$ to either side. This gives two paths through $`J\setminus\{z\}`$, the *resolutions* of $`M`$ at $`z`$. Resolutions at different points commute. A *full resolution* resolves all points of $`J`$. There are $`2^{|J|}`$ of them, and all of them are arcs.

Fix a complete hyperbolic metric of finite area on $`\Sigma\setminus P'`$ with universal cover $`\mathbb H`$ and deck group $`\Gamma`$. The two ends of a piece are different punctures, and two pieces of one path do not have the same pair of ends. So pieces are essential and pairwise non-homotopic. Realise them by disjoint simple geodesics. A *line* of $`M`$ is a lift of a piece. Different lines of $`M`$ have different pairs of ends. Two lines are *linked* if their ends are four distinct points that separate each other on $`\partial\mathbb H`$. Lines of one path are never linked. For paths $`M,N`$ on $`P'`$ let

```math
i(M,N)=\#\{\Gamma\text{-orbits of linked pairs }(A,L): A\text{ a line of }M,\ L\text{ a line of }N\}.
```

This is the number of crossings of the geodesic pieces outside $`P'`$. For arcs it agrees with the definition in Section 1. For arcs it does not increase when points of $`P'\setminus\{p,q\}`$ are deleted from $`P'`$.

### 3.2 Resolving one point

Let $`M`$ be a path through $`J`$, let $`z\in J`$, and let $`N`$ be a path through some $`J'`$, where $`z\in J'`$ is allowed. Use the upper half-plane with a lift of $`z`$ at $`\infty`$ whose stabiliser is generated by $`T(\zeta)=\zeta+1`$. The two pieces of $`M`$ at $`z`$ give vertical lines at $`m_1+\mathbb Z`$ and $`m_2+\mathbb Z`$ with $`m_1<m_2<m_1+1`$. The *windows* at $`\infty`$ are $`W_+=(m_1,m_2)`$ and $`W_-=(m_2,m_1+1)`$. Let $`M_+`$ be the resolution that joins the two vertical lines at $`m_1`$ and $`m_2`$ by a horizontal segment over $`W_+`$, and $`M_-`$ the other one. A line with real ends $`b_1<b_2`$ *covers* a window $`W`$ if $`[b_1,b_2]\supsetneq\overline W`$.

**Lemma 3.1.** Let $`n_\pm`$ be the number of pieces of $`N`$ at $`z`$ whose vertical lines lie in $`W_\pm`$ modulo $`\mathbb Z`$, with $`n_\pm=0`$ if $`z\notin J'`$. There are integers $`l_\pm\ge0`$, with $`l_\pm>0`$ if and only if a line of $`N`$ covers a translate of $`W_\pm`$, such that

```math
i(M_\pm,N)=i(M,N)+n_\pm-l_\pm .
```

Moreover $`l_+l_-=0`$, and $`n_+>0`$ implies $`l_+=0`$, and $`n_->0`$ implies $`l_-=0`$.

*Proof.* The two pieces of $`M`$ at $`z`$ are replaced in $`M_+`$ by one piece. It has a lift $`L_+`$ with ends $`m_1,m_2`$. The other pieces do not change. Every line of $`M`$ that ends at a lift of $`z`$ belongs to exactly one translate of the pair of vertical lines at $`m_1,m_2`$, because no piece has both ends at $`z`$. So $`i(M_+,N)-i(M,N)`$ is the sum of $`\lambda-\nu`$ over all lines $`L`$ of $`N`$, where $`\nu`$ is the number of vertical lines at $`m_1,m_2`$ that are linked with $`L`$, and $`\lambda`$ is $`1`$ if $`L`$ is linked with $`L_+`$ and $`0`$ otherwise.

If $`L`$ is vertical at $`b`$, then $`\nu=0`$, and $`\lambda=1`$ exactly when $`b\in W_+`$. These lines contribute $`n_+`$. Let $`L`$ have real ends $`b_1<b_2`$. It is linked with the vertical line at $`m_i`$ exactly when $`b_1<m_i<b_2`$. If $`b_1<m_1`$ and $`m_2<b_2`$, then $`\nu=2`$ and $`\lambda=0`$. If $`m_1\le b_1<m_2<b_2`$, then $`\nu=1`$, and $`\lambda=1`$ unless $`b_1=m_1`$. The case $`b_1<m_1<b_2\le m_2`$ is symmetric. In all other cases $`\nu=\lambda=0`$. So $`\lambda-\nu`$ is $`-2`$ or $`-1`$ if $`L`$ covers $`W_+`$, and $`0`$ otherwise. This proves the formula for $`M_+`$, and the one for $`M_-`$ is the same.

If a line of $`N`$ is vertical at $`b\in W_+`$ and a line $`(b_1,b_2)`$ of $`N`$ covers $`W_+`$, then $`b_1<b<b_2`$ and these two lines are linked. This is impossible. The same holds for $`W_-`$.

Finally suppose that $`L=(b_1,b_2)`$ covers $`W_+`$ and $`L'=(b_1',b_2')`$ covers $`W_-`$, after translations. The lines $`L`$ and $`TL`$ are not linked, so $`b_2\le b_1+1`$. If $`b_2=b_1+1`$, both ends of $`L`$ lie over the same puncture, which is impossible. So $`b_2<b_1+1`$ and likewise $`b_2'<b_1'+1`$. Hence

```math
b_1\le m_1\le b_2'-1\lt b_1'\le m_2\le b_2\lt b_1+1\le m_1+1\le b_2'.
```

If $`b_1'<b_2`$, then $`L`$ and $`L'`$ are linked, a contradiction. Otherwise $`b_1'=m_2=b_2`$, and $`b_1'<b_1+1\le b_2'<b_1'+1=b_2+1`$. If $`b_1+1<b_2'`$, then $`L'`$ and $`TL`$ are linked, a contradiction. If $`b_1+1=b_2'`$, then $`b_1=m_1`$ and $`[b_1,b_2]=\overline{W_+}`$, so $`L`$ does not cover $`W_+`$, a contradiction. $`\square`$

If $`z\notin J'`$, then $`n_\pm=0`$ and $`\max(i(M_+,N),i(M_-,N))=i(M,N)`$. Applying this at all points of $`J`$ gives, for every path $`M`$ and every arc $`N`$ on $`P'`$,

```math
i(M,N)=\max_{M^\ast}i(M^\ast,N), \tag{3.1}
```

where $`M^\ast`$ runs over the full resolutions of $`M`$. The same holds if $`N`$ is a path through a set $`J'`$ disjoint from $`J`$.

### 3.3 The fibre over a deleted puncture

Let $`z\in P'\setminus(J\cup\{p,q\})`$ and $`P''=P'\setminus\{z\}`$, and suppose $`\chi(\Sigma\setminus P'')<0`$. Every path $`M`$ through $`J`$ on $`P'`$ has an image on $`P''`$. Fix a path $`g`$ through $`J`$ on $`P''`$, represented by $`G\subset\Sigma`$ with $`z\notin G`$. Let $`\mathbb H''`$ be the universal cover of $`\Sigma\setminus P''`$ and $`\widetilde G`$ the preimage of $`G`$. Its components are properly embedded lines with pairwise different pairs of ends. So the graph $`\mathcal T_G`$, whose vertices are the components of $`\mathbb H''\setminus\widetilde G`$ and whose edges are the lines of $`\widetilde G`$, is a tree. Fix a lift $`\tilde z`$ of $`z`$.

If $`M`$ has image $`g`$, choose an isotopy $`\varphi_t`$ of $`\Sigma`$ that fixes $`P''`$, with $`\varphi_0=\mathrm{id}`$ and $`\varphi_1(M)=G`$. Lift the path $`\varphi_t(z)`$ to a path from $`\tilde z`$, and let $`v(M)`$ be the component that contains its end.

**Lemma 3.2.** The map $`M\mapsto v(M)`$ is a well-defined bijection from the paths through $`J`$ on $`P'`$ with image $`g`$ to the vertices of $`\mathcal T_G`$. Write $`M_v`$ for the path with $`v(M_v)=v`$. If $`\ell`$ is the edge between $`v`$ and $`v'`$, then moving $`z`$ onto $`\ell`$ gives a path $`\widehat M_\ell`$ through $`J\cup\{z\}`$ whose two resolutions at $`z`$ are $`M_v`$ and $`M_{v'}`$. Every path through $`J\cup\{z\}`$ on $`P'`$ whose resolutions at $`z`$ have image $`g`$ is $`\widehat M_\ell`$ for exactly one edge $`\ell`$.

*Proof.* Let $`\varphi,\varphi'`$ be two isotopies for $`M`$. Then $`\chi_t=\varphi'_t\varphi_t^{-1}`$ is an isotopy from the identity to a map $`\chi_1`$ with $`\chi_1(G)=G`$. Its lift $`\tilde\chi_1`$ that starts at the identity fixes $`\partial\mathbb H''`$ and takes the end of one lifted path to the end of the other. It maps each line of $`\widetilde G`$ to a line with the same ends, which is the same line. So it preserves every line and every component, and $`v(M)`$ is well defined. If $`v(M)=v(M')`$, join the ends of the two lifted paths inside the component. After composing $`\varphi`$ with an isotopy that preserves $`G`$ we may assume that $`\varphi_1(z)=\varphi_1'(z)`$ and that the two paths of $`z`$ are homotopic with fixed ends in $`\Sigma\setminus P''`$. Then $`(\varphi_1')^{-1}\varphi_1`$ maps $`M`$ to $`M'`$, fixes $`P'`$ and is isotopic to the identity relative to $`P'`$ by the Birman exact sequence [FM, Theorem 4.6]. So $`M=M'`$. Every vertex occurs, since $`z`$ can be moved along any path by an isotopy that fixes $`P''`$.

For the statement on $`\ell`$ take a representative of $`M_v`$ for which $`z`$ lies in the component $`v`$, close to $`\ell`$, and move $`z`$ across $`\ell`$ along a short path that meets $`\widetilde G`$ only once. Halfway $`z`$ lies on $`\ell`$. Conversely let $`X`$ be a path through $`J\cup\{z\}`$ whose image after forgetting $`z`$ is $`g`$. The construction of $`v(M)`$ applies to $`X`$. An isotopy that takes $`X`$ to $`G`$ takes $`z`$ to a point of $`G`$, and the lifted path ends on a line $`\ell`$, which does not depend on the isotopy because $`\tilde\chi_1`$ preserves every line. As before, $`\ell`$ determines $`X`$. $`\square`$

In particular a path through $`J\cup\{z\}`$ is determined by its two resolutions at $`z`$, and by induction a path through $`J`$ is determined by its full resolutions, labelled by the sides chosen at the points of $`J`$.

**Lemma 3.3.** Let $`N`$ be a path on $`P'`$ through some $`J'\not\ni z`$, and let $`v_0,v_1,\dots,v_d`$ be a path without repetition in $`\mathcal T_G`$. Then $`i(M_{v_j},N)\le\max(i(M_{v_0},N),i(M_{v_d},N))`$ for all $`j`$.

*Proof.* Write $`f(v)=i(M_v,N)`$. It suffices to show for consecutive vertices $`v_0,v_1,v_2`$ of the path that $`f(v_0)<f(v_1)`$ implies $`f(v_1)<f(v_2)`$. Indeed, then $`f`$ is strictly increasing along the path once it has increased, so it is at most the maximum of its end values.

Let $`X=\widehat M_{\ell}`$ and $`Y=\widehat M_{\ell'}`$ for the edges $`\ell=v_0v_1`$ and $`\ell'=v_1v_2`$. Choose signs so that $`M_{v_1}=X_+=Y_+`$, $`M_{v_0}=X_-`$ and $`M_{v_2}=Y_-`$. Use the notation of Section 3.2 with $`z`$ at $`\infty`$: $`m_i,L_+`$ for $`X`$ and $`m_i',L_+'`$ for $`Y`$. By Lemma 3.1, $`f(v_0)<f(v_1)`$ gives $`l_-(X)>0`$. So there is a line $`L=(b_1,b_2)`$ of $`N`$ that covers $`W_-(X)=(m_2,m_1+1)`$.

*Claim: $`[m_1',m_2']\subset[m_2,m_1+1]`$ after a translation of $`Y`$ by an integer.* Realise $`M_{v_1}`$ by geodesics on $`\Sigma\setminus P'`$. Both $`L_+`$ and $`L_+'`$ are lines of $`M_{v_1}`$. Let $`U`$ be the component of the complement of the lines of $`M_{v_1}`$ that contains a horoball at $`\infty`$. By the definition of the resolutions, $`L_+`$ and $`L_+'`$ are reached from $`\infty`$ by arcs $`\alpha,\alpha'`$ in $`U`$ that descend over $`W_+(X)`$ and $`W_+(Y)`$. So both lie on the boundary of $`U`$.

They are not translates of each other under $`\langle T\rangle`$. To see this, fill in $`z`$. The inclusion $`\Sigma\setminus P'\subset\Sigma\setminus P''`$ lifts to a map $`F:\mathbb H\to\mathbb H''`$ for which $`F(\zeta)`$ tends to $`\tilde z`$ as $`\mathrm{Im}\,\zeta\to\infty`$. It satisfies $`F\circ T=F`$, because the loop around $`z`$ is trivial in $`\Sigma\setminus P''`$. Let $`G_0`$ be the chosen realisation of $`M_{v_1}`$. As in the definition of $`v(M_{v_1})`$, choose an isotopy of $`\Sigma`$ that fixes $`P''`$ and takes $`G_0`$ to $`G`$. Lift it to $`\mathbb H''`$, starting at the identity, and let $`\Psi`$ be the time-one map of the lift. Then $`\Psi(\tilde z)`$ lies in the component $`v_1`$. The map $`\Psi F`$ takes lines of $`M_{v_1}`$ to lines of $`\widetilde G`$, and it takes $`U`$ into the component $`v_1`$. It takes $`\alpha`$ and $`\alpha'`$ to arcs in $`v_1`$ from $`\Psi(\tilde z)`$ to the lines $`\Psi F(L_+)`$ and $`\Psi F(L_+')`$. Moving $`z`$ along $`\alpha`$ onto the path gives $`X=\widehat M_\ell`$, and moving it along $`\alpha'`$ gives $`Y=\widehat M_{\ell'}`$. So $`\Psi F(L_+)=\ell\ne\ell'=\Psi F(L_+')`$ by Lemma 3.2, while $`\Psi F(T^jL_+)=\Psi F(L_+)`$ for all $`j`$.

The lines $`T^jL_+`$ and $`L_+'`$ are therefore different lines of $`M_{v_1}`$. They are not linked and do not have the same two ends. If one of the intervals $`[m_1,m_2]+j`$ and $`[m_1',m_2']`$ contained the other, one of the two lines would separate the other from $`\infty`$, but both lie on the boundary of $`U`$. So the interiors of the intervals are disjoint for all $`j`$, and the claim follows.

By the claim $`[b_1,b_2]\supsetneq[m_2,m_1+1]\supset[m_1',m_2']`$, so $`L`$ covers $`W_+(Y)`$. By Lemma 3.1, $`l_+(Y)>0`$ and $`l_-(Y)=0`$, and $`f(v_2)=i(Y,N)>i(Y,N)-l_+(Y)=f(v_1)`$. $`\square`$

## 4. Eliminating punctures

A finite set $`\mathcal A`$ of paths through $`J`$ on $`P'`$ is *$`k`$-bounded* if $`i(M^\ast,N^\ast)\le k`$ for all $`M,N\in\mathcal A`$, all full resolutions $`M^\ast`$ of $`M`$ and all full resolutions $`N^\ast`$ of $`N`$. The case $`M=N`$ is included. For $`J=\emptyset`$ this is the definition of a $`k`$-system.

For a set $`R`$ of paths on $`P'`$ through one set $`J`$ and for $`z\in P'\setminus(J\cup\{p,q\})`$ let $`\overline R`$ be the set of all $`M_v`$, where $`v`$ lies on a path in some tree $`\mathcal T_G`$ between two vertices that belong to members of $`R`$.

**Lemma 4.1.** If $`\mathcal A`$ is $`k`$-bounded, then so is $`\overline{\mathcal A}`$.

*Proof.* Let $`M'\in\overline{\mathcal A}`$ lie between $`M_1,M_2\in\mathcal A`$, and let $`N`$ be a full resolution of a member of $`\mathcal A`$. By (3.1), Lemma 3.3 and (3.1) again

```math
i((M')^\ast,N)\le i(M',N)\le\max_{a=1,2}i(M_a,N)=\max_{a,M_a^\ast}i(M_a^\ast,N)\le k .
```

If $`M''\in\overline{\mathcal A}`$ lies between $`M_3,M_4\in\mathcal A`$, the same chain with $`N=(M')^\ast`$ gives $`i((M'')^\ast,(M')^\ast)\le\max_{a,M_a^\ast}i(M_a^\ast,(M')^\ast)\le k`$, where $`a=3,4`$ and the last step is the bound just shown. $`\square`$

**Lemma 4.2.** Let $`\mathcal A`$ be a $`k`$-bounded set of paths through $`J`$ on $`P'`$, let $`z\in P'\setminus(J\cup\{p,q\})`$ and suppose $`\chi(\Sigma\setminus P'')<0`$ for $`P''=P'\setminus\{z\}`$. There are a $`k`$-bounded set $`\mathcal A_0`$ of paths through $`J`$ on $`P''`$ and a $`k`$-bounded set $`\mathcal A_1`$ of paths through $`J\cup\{z\}`$ on $`P'`$ with $`|\mathcal A|=|\mathcal A_0|+|\mathcal A_1|`$.

*Proof.* Let $`\mathcal A_0`$ be the set of images. It is $`k`$-bounded, since resolutions commute with deleting $`z`$ and intersection numbers of arcs do not increase. For each $`g\in\mathcal A_0`$ choose a member $`M_g`$ of $`\mathcal A`$ over $`g`$. For every other member $`M`$ of $`\mathcal A`$ over $`g`$ let $`\ell(M)`$ be the last edge of the path in $`\mathcal T_G`$ from $`v(M_g)`$ to $`v(M)`$. Let $`\mathcal A_1`$ consist of all $`\widehat M_{\ell(M)}`$. By Lemma 3.2 a path $`\widehat M_\ell`$ determines $`g`$ and the edge $`\ell`$, and $`\ell(M)`$ determines $`M`$ as the path at the end farther from $`v(M_g)`$. So $`|\mathcal A_1|=|\mathcal A|-|\mathcal A_0|`$. Both ends of $`\ell(M)`$ belong to members of $`\overline{\mathcal A}`$, so every full resolution of a member of $`\mathcal A_1`$ is a full resolution of a member of $`\overline{\mathcal A}`$. By Lemma 4.1 $`\mathcal A_1`$ is $`k`$-bounded. $`\square`$

From now on, except in the proof of Theorem 3, $`\Sigma=S^2`$. For $`j\ge1`$ let $`a_j(k)`$ be the largest size of a $`k`$-bounded set of paths through $`J`$ on $`\{p,q\}\cup J`$, where $`|J|=j`$. It is finite by Lemma 5.3 below. On the sphere with three punctures there is exactly one arc from $`p`$ to $`q`$ and exactly one path through the third puncture. Hence $`a_1(k)=1`$.

**Proposition 4.3.** $`N_k(n)\le\sum_{j\ge1}\binom mj a_j(k)`$ for $`m=n-2\ge1`$.

*Proof.* Let $`z_1,\dots,z_m`$ be the punctures other than $`p,q`$. Apply Lemma 4.2 to a $`k`$-system and to all sets it produces, for $`z=z_m,\dots,z_2`$. At least the three punctures $`p,q,z_1`$ always remain. The result is a $`k`$-bounded set $`\mathcal A_I`$ of paths through $`I`$ on $`\{p,q,z_1\}\cup I`$ for every $`I\subset\{z_2,\dots,z_m\}`$, and the sizes of these sets add up to the size of the $`k`$-system. For $`I=\emptyset`$ the size is at most $`1=a_1(k)`$. For $`I\ne\emptyset`$ apply Lemma 4.2 once more, to $`z_1`$. This gives $`|\mathcal A_I|\le a_{|I|}(k)+a_{|I|+1}(k)`$. The sum of all these bounds is

```math
a_1(k)+\sum_{i\ge1}\binom{m-1}i\bigl(a_i(k)+a_{i+1}(k)\bigr)=\sum_{j\ge1}\binom mj a_j(k).\qquad\square
```

## 5. Paths through all punctures

Let $`J`$ be a set of $`j\ge1`$ punctures and $`P'=\{p,q\}\cup J`$. In this section all paths are paths through $`J`$ on $`P'`$. For such paths let

```math
D(X,Y)=\max i(X^\ast,Y^\ast)
```

over all full resolutions $`X^\ast`$ of $`X`$ and $`Y^\ast`$ of $`Y`$. So a set is $`k`$-bounded if and only if $`D\le k`$ for all pairs of members, equal members included.

For $`X\neq Y`$ a *run* is a maximal common subpath, that is, a maximal sequence of punctures that are consecutive on $`X`$ and on $`Y`$ (in the same or in the opposite order) and for which the pieces between consecutive terms are homotopic. A single puncture may be a run. Every puncture lies in exactly one run. Let $`r_\rho`$ be the number of points of $`J`$ in the run $`\rho`$. A run is *terminal* if it contains $`p`$ or $`q`$. At each end of a run that is not $`p`$ or $`q`$, the path $`Y`$ leaves $`X`$ to the left or to the right of $`X`$. For a run $`\rho`$ that is not terminal let $`\delta_\rho=1`$ if

* $`r_\rho`$ is odd and $`Y`$ leaves $`X`$ on the same side at both ends of $`\rho`$, or
* $`r_\rho`$ is even and $`Y`$ leaves $`X`$ on different sides at the two ends,

and $`\delta_\rho=0`$ otherwise. For a terminal run let $`\delta_\rho=0`$.

**Lemma 5.1.** If $`X\ne Y`$, then $`D(X,Y)\ge i(X,Y)+\sum_\rho(r_\rho+\delta_\rho)=i(X,Y)+j+\sum_\rho\delta_\rho`$.

*Proof.* The arc $`X^\ast`$ avoids $`J`$, so by (3.1) $`D(X,Y)=\max_{X^\ast}i(X^\ast,Y)`$. We resolve $`X`$ at the points of $`J`$ one after the other and keep $`Y`$ fixed. Call the current path $`X'`$. A piece of $`X'`$ that is not a piece of $`X`$ is called *merged*. At each step we resolve at a point $`w`$ towards a side with $`n>0`$ in Lemma 3.1, where $`M=X'`$ and $`N=Y`$. Then $`l=0`$ on this side, and $`i(X',Y)`$ grows by $`n`$. We need two facts about such steps.

(a) *A merged piece is not homotopic to a piece of $`Y`$.* In the notation of Section 3.2 the new piece has a lift $`L_\pm`$ that is linked with a vertical line of $`Y`$, because $`n_\pm>0`$. Lines of $`Y`$ are not linked with each other.

(b) *Let $`x`$ be a piece of $`X'`$ from $`w`$ to $`u\in J`$ that is replaced by the merged piece $`x'`$ from $`w'`$ to $`u`$ when we resolve at $`w`$. If a piece $`y`$ of $`Y`$ at $`u`$ is not homotopic to $`x`$, then it stays on the same side of $`X'`$ at $`u`$.* Put a lift of $`w`$ at $`\infty`$ such that the resolution is over $`W_+=(m_1,m_2)`$, where $`m_1`$ is a lift of $`u`$ and $`m_2`$ a lift of $`w'`$. (The case with $`m_1`$ and $`m_2`$ exchanged is the same.) The side of $`y`$ could change only if some line $`(m_1,b)`$ of $`Y`$ over $`y`$ had $`b\in(m_2,\infty)`$, the open arc between the ends $`\infty`$ and $`m_2`$ of the lifts of $`x`$ and $`x'`$ at $`m_1`$ (note $`b\neq\infty`$ by assumption and $`b\ne m_2`$ by (a)). Such a line covers $`W_+`$, but $`l_+=0`$.

Now treat the runs in any order. Let $`\rho`$ be a run that is not terminal, with points $`w_1,\dots,w_r`$ in the order of $`X`$. Let $`\sigma\in\{\text{left},\text{right}\}`$ be the side of $`X`$ on which $`Y`$ leaves at $`w_1`$, let $`\tau`$ be the side at $`w_r`$, and let $`-\sigma`$ be the side opposite to $`\sigma`$. By (a) and (b), what was done in other runs does not change these sides, and the pieces of $`X`$ inside $`\rho`$ are still present. Resolve at $`w_1,w_2,\dots,w_r`$.

Let first $`r\ge2`$. At $`w_1`$ one piece of $`Y`$ is homotopic to the next piece of $`X'`$, and the other one is on the side $`\sigma`$. We resolve to the side $`\sigma`$ and gain $`1`$. Now $`X'`$ passes $`w_1`$ on the side $`\sigma`$, so $`w_1`$ is on the side $`-\sigma`$ of $`X'`$, and at $`w_2`$ the piece of $`Y`$ from $`w_2`$ to $`w_1`$ leaves $`X'`$ on the side $`-\sigma`$. If $`2<r`$, the other piece of $`Y`$ at $`w_2`$ is again homotopic to the next piece of $`X'`$. We resolve to the side $`-\sigma`$ and gain $`1`$. Continuing, we gain $`1`$ at each of $`w_1,\dots,w_{r-1}`$, and at $`w_r`$ the piece of $`Y`$ from $`w_r`$ to $`w_{r-1}`$ is on the side $`(-1)^{r-1}\sigma`$ of $`X'`$, while the other piece of $`Y`$ at $`w_r`$ is on the side $`\tau`$. If $`\tau=(-1)^{r-1}\sigma`$, we resolve to this side and gain $`2`$. Otherwise we gain $`1`$. For $`r=1`$ the two pieces of $`Y`$ at $`w_1`$ are on the sides $`\sigma`$ and $`\tau`$, and the last two sentences apply as well. The total gain is $`r+\delta_\rho`$.

Let $`\rho`$ be terminal, for instance with $`p`$ as an end, and with points $`w_1,\dots,w_r`$ of $`J`$ in the order in which one meets them on the way to $`p`$. As $`X\ne Y`$, the run does not contain both $`p`$ and $`q`$, so $`Y`$ leaves $`X`$ at $`w_1`$. The same procedure gains $`1`$ at each of $`w_1,\dots,w_r`$. $`\square`$

**Lemma 5.2.** $`D(X,X)\ge j-1`$.

*Proof.* Let $`Y=X`$ and let $`w_1,\dots,w_j`$ be the points of $`J`$ in the order of $`X`$. Resolve $`X`$ at $`w_1`$ to any side. Here $`n_\pm=0`$, and $`l_\pm=0`$ because a line that covers a window of $`X`$ is linked with a vertical line of $`X`$. So $`i(X',Y)=0`$ after this step. As in the proof of Lemma 5.1, the piece of $`Y`$ from $`w_2`$ to $`w_1`$ is now on one side of $`X'`$, and we gain $`1`$ at each of $`w_2,\dots,w_j`$. Fact (b) is not needed here, since the points are treated in their order on $`X`$. $`\square`$

**Lemma 5.3.** $`a_j(k)=0`$ for $`j\ge k+2`$, $`a_{k+1}(k)\le1`$, and $`a_j(k)`$ is finite for all $`j`$ and $`k`$.

*Proof.* The first two statements follow from Lemmas 5.2 and 5.1. Let $`X`$ be a member of a $`k`$-bounded set. By Lemma 5.1 every other member $`Y`$ has $`i(X,Y)\le k-j`$. The complement of $`X`$ in the sphere is a disc. So $`Y`$ is given by finitely many chords of a polygon, and only finitely many isotopy classes $`Y`$ have $`i(X,Y)\le k-j`$. Their number does not depend on $`X`$, because every path through $`J`$ is mapped to every other one by a homeomorphism that preserves $`\{p\}`$, $`\{q\}`$ and $`J`$. $`\square`$

## 6. Four punctures

Let $`P=\{p,q,z,w\}`$. We use the standard model [FM, §2.2.5]. The sphere is the quotient of $`\mathbb R^2`$ by the group generated by the translations by $`2\mathbb Z^2`$ and by $`-1`$, and the punctures are the images of $`\mathbb Z^2`$. Let $`p`$ and $`q`$ be the images of $`(0,0)`$ and $`(1,0)`$. Let $`z`$ and $`w`$ be the images of $`(0,1)`$ and $`(1,1)`$. The arcs from $`p`$ to $`q`$ are the images of the segments from $`0`$ to $`t`$, where $`t=(x,y)`$ is primitive, $`x`$ is odd and $`y`$ is even, and $`\pm t`$ give the same arc. Let $`V`$ be the set of these vectors $`t`$.

**Lemma 6.1.** If $`t\neq\pm t'`$ in $`V`$, then the arcs have $`i=\frac12|\det(t,t')|-1`$.

*Proof.* Straight arcs are in minimal position. In the torus $`\mathbb R^2/2\mathbb Z^2`$ the preimages of the arcs are the closed geodesics through $`0`$ with classes $`2t`$ and $`2t'`$. They meet in $`|\det(2t,2t')|/4=|\det(t,t')|`$ points. Two of these are the points over $`p`$ and $`q`$. The other ones are exchanged in pairs by $`-1`$. $`\square`$

**Proposition 6.2.** $`N_k(4)=k+2`$.

*Proof.* The lower bound is Theorem 1. Let $`A\subset V`$ be a finite set with $`A=-A`$ that represents a $`k`$-system of at least two arcs, and let $`t`$ be a vertex of the convex hull of $`A`$. There is $`B\in SL_2(\mathbb Z)`$ with $`Bt=(1,0)`$. Since $`t\equiv(1,0)`$ modulo $`2`$, $`B`$ maps $`V`$ to $`V`$. So we may assume $`t=(1,0)`$. Every other arc of the system has a representative $`(x,2h)\in A`$ with $`h\geq1`$, and $`h-1\le k`$ by Lemma 6.1. Suppose two different arcs have the same $`h`$. Then their representatives differ by $`2lt`$ with an integer $`l\neq0`$, because both first coordinates are odd. So $`lt`$ is the midpoint of the points $`v'`$ and $`-v`$ of $`A`$, where $`v'=v+2lt`$. These two points are different, because their second coordinates have opposite signs. If $`|l|=1`$, then $`t`$ or $`-t`$ is the midpoint of a segment in the convex hull. If $`|l|>1`$, then $`t`$ is an inner point of the segment from $`-lt`$ to $`lt`$. Both contradict the choice of $`t`$. So there are at most $`k+1`$ other arcs. $`\square`$

**Lemma 6.3.** Let $`X`$ be a path through $`\{z,w\}`$ on $`P`$. Its full resolutions are $`t,t,t+2s,t-2s`$ up to sign, for some $`t\in V`$ and $`s\in\mathbb Z^2`$ with $`\det(t,s)=1`$. The path $`X`$ is determined by $`t`$ and the pair $`\{\pm(t+2s),\pm(t-2s)\}`$.

*Proof.* Let $`X_0`$ be the path $`p,z,w,q`$ along three sides of the unit square $`[0,1]^2`$. The square is a face of the pillowcase, and $`[0,1]\times[1,2]`$ is a copy of the other face. If $`X_0`$ is pushed into the same face at $`z`$ and at $`w`$, it becomes the fourth side $`(1,0)`$, because the faces contain no punctures. If it is pushed into different faces, it crosses the side $`zw`$ once and becomes $`(1,2)`$ or $`(1,-2)`$. This is the claim for $`t=(1,0)`$ and $`s=(0,1)`$. Let $`X`$ be any path. The complements of $`X_0`$ and $`X`$ are discs, so there is an orientation-preserving homeomorphism of the sphere that maps $`X_0`$ to $`X`$. It fixes $`p`$ and $`q`$ and preserves $`\{z,w\}`$. Up to isotopy it is induced by a matrix $`B\in SL_2(\mathbb Z)`$, which is unique up to sign [FM, Proposition 2.7]. So the resolutions of $`X`$ are as stated with $`t=B(1,0)`$ and $`s=B(0,1)`$, and $`X`$ is determined by $`(t,s)`$ up to a common sign. Fix $`t`$. The vectors $`s'`$ with $`\det(t,s')=1`$ are $`s'=s+at`$ with $`a\in\mathbb Z`$. The arcs $`\pm(t+2s'),\pm(t-2s')`$ are those of $`2s+(2a+1)t`$ and $`2s+(2a-1)t`$. So the pair determines $`a`$. $`\square`$

**Proposition 6.4.** $`a_2(k)\le k`$ for all $`k\ge1`$.

*Proof.* Let $`\mathcal A`$ be a nonempty $`k`$-bounded set of paths through $`\{z,w\}`$ on $`P`$. After $`w`$ is deleted there is only one arc, so by Lemma 3.2 the arcs on $`P`$ are the vertices of one tree $`\mathcal T`$, whose edges are given by the paths through $`w`$ alone. Let $`X\in\mathcal A`$, with $`t,s`$ as in Lemma 6.3. The two resolutions of $`X`$ at $`z`$ are paths through $`w`$. In the proof of Lemma 6.3 the four resolutions of $`X_0`$ are $`(1,0)`$ if the faces at $`z`$ and $`w`$ agree and $`(1,\pm2)`$ if they differ. So the two resolutions at $`z`$ are the edges from $`t`$ to $`t+2s`$ and from $`t`$ to $`t-2s`$.

Let $`H`$ be the smallest subtree of $`\mathcal T`$ that contains all full resolutions of all members of $`\mathcal A`$. These resolutions form a $`k`$-system. By Lemma 4.1 with $`J=\emptyset`$ and $`w`$ in the role of $`z`$, the vertices of $`H`$ form a $`k`$-system as well. By Proposition 6.2 the number $`h`$ of vertices of $`H`$ is at most $`k+2`$.

Fix a vertex $`t`$ of $`H`$ of degree $`d`$ in $`H`$, and fix $`s_0`$ with $`\det(t,s_0)=1`$. By Lemma 6.3 every member $`X`$ of $`\mathcal A`$ with double resolution $`t`$ corresponds to two arcs $`2s_0+(2a+1)t`$ and $`2s_0+(2a-1)t`$ with some $`a\in\mathbb Z`$, both adjacent to $`t`$ in $`H`$. The arcs $`2s_0+(2a+1)t`$ for different $`a\in\mathbb Z`$ are different. So at most $`d-1`$ values of $`a`$ occur. The sum of $`d-1`$ over all vertices of $`H`$ is $`2(h-1)-h=h-2\le k`$. $`\square`$

## 7. Crosscaps

**Proposition 7.1.** $`a_k(k)\le k`$ for all $`k\ge1`$.

*Proof.* Let $`j=k`$, let $`|J|=j`$ and $`P'=\{p,q\}\cup J`$, and let $`\mathcal A`$ be a $`k`$-bounded set of $`r\ge2`$ paths through $`J`$ on $`P'`$. By Lemma 5.1, $`i(X,Y)=0`$ and $`\delta_\rho=0`$ for all $`X\neq Y`$ in $`\mathcal A`$ and all their runs.

Replace a small disc around each $`z\in J`$ by a crosscap: remove the open disc and identify opposite points of its boundary circle. The result is a closed nonorientable surface $`N`$ with $`\chi(N)=2-j`$. Let $`c_z`$ be the core of the crosscap at $`z`$, that is, the image of the circle. The curves $`c_z`$ are disjoint, and collapsing each $`c_z`$ to a point gives back the sphere with the points $`z`$.

*Passing a crosscap.* Let $`C`$ be the closed Möbius band formed by the crosscap at $`z`$ and a collar, and let $`e_1,e_2`$ be two points of $`\partial C`$. Move them to opposite points by an isotopy of circles in the collar, and join them straight through the crosscap. This gives a simple arc in $`C`$ that meets $`c_z`$ once. If $`e_1,e_1',e_2,e_2'`$ lie on $`\partial C`$ in this cyclic order, then one isotopy moves $`e_1,e_2`$ and $`e_1',e_2'`$ to two pairs of opposite points, and the two arcs are disjoint. Simple arcs in $`C`$ with ends $`e_1,e_2`$ that meet $`c_z`$ once are isotopic relative to $`\partial C`$. Indeed, cutting $`C`$ along $`c_z`$ gives an annulus with the boundary circles $`\partial C`$ and $`\tilde c`$, where $`\tilde c`$ covers $`c_z`$ twice. The arc becomes two disjoint arcs across this annulus, which end at opposite points of $`\tilde c`$. Follow both arcs inwards. As they are disjoint, the angle from the first to the second one can be followed continuously and, up to isotopy, stays between $`0`$ and $`2\pi`$. So it ends at $`\pi`$, and the difference of the turning angles of the two arcs is determined by $`e_1`$ and $`e_2`$. Their common part can be changed by rotating $`\tilde c`$, which slides the crossing point along $`c_z`$. In particular a full twist in the collar does not change the isotopy class of such an arc.

For a path $`X`$ through $`J`$ let $`\hat X\subset N`$ be the arc from $`p`$ to $`q`$ that follows $`X`$ and passes each crosscap in this way. It is well defined up to isotopy in $`N`$ that fixes $`p`$ and $`q`$, and it meets each $`c_z`$ exactly once.

*Claim 1. If $`X\ne Y`$ belong to $`\mathcal A`$, then $`\hat X`$ and $`\hat Y`$ have representatives that are disjoint except for their ends and that both meet each $`c_z`$ exactly once.* As $`i(X,Y)=0`$, pieces of $`X`$ and $`Y`$ that are not homotopic can be drawn disjoint. We draw homotopic pieces parallel to each other and only have to choose the sides. At a crosscap no crossing is needed if the two pieces of $`Y`$ leave $`X`$ on different sides. Let $`\rho`$ be a run that is not terminal, with points $`w_1,\dots,w_r`$ in the order of $`X`$, and let $`Y`$ leave $`X`$ on the side $`\sigma`$ at $`w_1`$ and on the side $`\tau`$ at $`w_r`$. Draw the piece of $`Y`$ between $`w_1`$ and $`w_2`$ on the side $`-\sigma`$ of $`X`$, the next one on the side $`\sigma`$, and so on. The piece between $`w_{r-1}`$ and $`w_r`$ is on the side $`(-1)^{r-1}\sigma`$. There is no crossing at $`w_1,\dots,w_{r-1}`$, and none at $`w_r`$ if $`\tau=(-1)^r\sigma`$. This is the condition $`\delta_\rho=0`$, and it covers $`r=1`$ as well. In a terminal run start at the end where $`Y`$ leaves $`X`$ and alternate sides in the same way until $`p`$ or $`q`$.

*Claim 2. If $`X\neq Y`$ belong to $`\mathcal A`$, then $`\hat X`$ and $`\hat Y`$ are not homotopic in $`N\setminus\{p,q\}`$.* Suppose they are. Take the representatives from Claim 1. They bound a disc $`\Delta`$ in $`N`$ whose boundary is $`\hat X\cup\hat Y`$ and whose interior contains neither $`p`$ nor $`q`$. Each $`c_z`$ meets the boundary of $`\Delta`$ in one point of $`\hat X`$ and one point of $`\hat Y`$, so $`c_z\cap\Delta`$ is an arc that joins these two points. These $`j`$ arcs are disjoint and cut $`\Delta`$ into $`j+1`$ discs. Hence $`X`$ and $`Y`$ meet $`J`$ in the same order. Collapse the curves $`c_z`$. The $`i`$-th disc shows that the $`i`$-th pieces of $`X`$ and $`Y`$ are homotopic in $`S^2\setminus P'`$. So $`X=Y`$, a contradiction.

Since $`\chi(N\setminus\{p,q\})=-j<0`$, geodesic representatives of the arcs $`\hat X`$, $`X\in\mathcal A`$, in a hyperbolic metric on $`N\setminus\{p,q\}`$ are $`r`$ pairwise different and, by Claim 1, pairwise disjoint arcs $`e_1,\dots,e_r`$ from $`p`$ to $`q`$, numbered in their cyclic order at $`p`$. The curves $`c_z`$ form a basis of $`H_1(N;\mathbb Z/2)`$ with $`c_z\cdot c_{z'}=\delta_{zz'}`$. The closed curve $`e_a\cup e_b`$ meets each $`c_z`$ an even number of times, counted modulo $`2`$ up to homotopy. So it is zero in $`H_1(N;\mathbb Z/2)`$, and it separates $`N`$ into two parts. The two sectors at $`p`$ between $`e_a`$ and $`e_b`$ lie in different parts.

Cut $`N`$ along $`e_1\cup\dots\cup e_r`$. The curve $`e_a\cup e_{a+1}`$ separates the sector at $`p`$ between $`e_a`$ and $`e_{a+1}`$ from all other sectors. So the $`r`$ sectors at $`p`$ between consecutive arcs lie in different components. Every boundary circle of a component runs through $`p`$ and so contains a corner at $`p`$. Thus there are exactly $`r`$ components $`R_1,\dots,R_r`$, and each is a compact surface with one boundary circle, which consists of two consecutive arcs. If $`R_a`$ were a disc, these two arcs would be homotopic, against Claim 2. So $`\chi(R_a)\le0`$. The Euler characteristic of the graph $`e_1\cup\dots\cup e_r`$ is $`2-r`$. Hence

```math
2-j=\chi(N)=2-r+\sum_{a=1}^r\chi(R_a)\le2-r,
```

that is, $`r\le j=k`$. $`\square`$

## 8. Proof of the theorems

By Vandermonde's identity

```math
\sum_{j\ge1}\binom mj\binom k{j-1}=\binom{m+k}{k+1}. \tag{8.1}
```

By Proposition 4.3, equality in Theorem 1 for a given $`k`$ and all $`n`$ follows from the inequalities $`a_j(k)\le\binom k{j-1}`$ for all $`j`$. They hold

* for $`j=1`$, as $`a_1(k)=1`$,
* for $`j=2`$ by Proposition 6.4 if $`k\ge1`$, and by Lemma 5.3 if $`k=0`$,
* for $`j=k`$ by Proposition 7.1,
* for $`j=k+1`$ and $`j\ge k+2`$ by Lemma 5.3.

If $`k\le3`$, this covers all $`j`$, which proves part 1 of Theorem 2. Part 2 is Proposition 6.2 together with the fact that there is one arc for $`n=3`$. For $`k=4,5,6`$ the remaining values are

```math
a_3(4)=6,\qquad a_3(5)=a_4(5)=10,\qquad a_3(6)=a_5(6)=15,\qquad a_4(6)=20 .
```

They are computed in Section 9 and equal $`\binom k{j-1}`$. This proves part 3.

*Proof of Theorem 3.* For the sphere, Proposition 4.3, Lemma 5.3 and Proposition 7.1 give for $`k\ge1`$

```math
N_k(n)\le\binom m{k+1}+k\binom mk+\sum_{j=1}^{k-1}\binom mj a_j(k)=\binom{m+k}{k+1}+O_k(m^{k-1}),
```

since by (8.1) the first two terms are the first two terms of $`\binom{m+k}{k+1}`$. Theorem 1 gives the lower bound. For $`k=0`$ the statement is part of Theorem 2.

Now let $`g\ge1`$. Sections 3 and 4 up to Lemma 4.2 hold for every closed orientable surface $`\Sigma`$, and $`\chi(\Sigma\setminus\{p,q\})<0`$, so all $`m`$ other punctures can be eliminated. The result is $`N_k(g,n)\le\sum_{j\ge0}\binom mj a^g_j(k)`$, where $`a_j^g(k)`$ is the largest size of a $`k`$-bounded set of paths through $`J`$ on $`\{p,q\}\cup J\subset\Sigma`$ with $`|J|=j`$. The proofs of Lemmas 5.1 and 5.2 only use Section 3. So $`a^g_{k+1}(k)\le1`$ and $`a_j^g(k)=0`$ for $`j\ge k+2`$. The numbers $`a_j^g(k)`$ with $`j\le k`$ are finite: the full resolutions of the members form a $`k`$-system on a fixed surface, whose size is bounded [JMM], and by the remark after Lemma 3.2 a path is determined by its $`2^j`$ labelled full resolutions. So $`N_k(g,n)\le\binom m{k+1}+O_{k,g}(m^k)`$. For the lower bound take the $`k`$-system of Theorem 1, and replace a small disc in the sphere that does not meet any of its arcs by a surface of genus $`g`$ with one boundary circle. The arcs remain pairwise non-homotopic, since collapsing the new part to a point gives back the sphere. $`\square`$

## 9. The computation

Let $`J`$ have $`j`$ elements and let $`X_0`$ be the path along a straight segment that contains $`p`$, the points of $`J`$ and $`q`$ in this order. Every $`k`$-bounded set can be moved by a homeomorphism so that it contains $`X_0`$. By Lemma 5.1 every other member $`Y`$ has $`i(X_0,Y)\le k-j`$.

The program [`checks/aj.cpp`](checks/aj.cpp) cuts the sphere along $`X_0`$. The result is a polygon with $`2(j+1)`$ sides. A path $`Y`$ in minimal position with $`X_0`$ becomes a set of disjoint chords of the polygon that join sides and corners. A piece of $`Y`$ that is homotopic to a piece of $`X_0`$ is drawn as a chord between neighbouring corners. Each puncture in $`J`$ has two ends of $`Y`$, distributed over its two corners, and $`p`$ and $`q`$ have one end each. The program lists all numbers of crossings of $`Y`$ with the $`j+1`$ pieces of $`X_0`$ that add up to at most $`k-j`$, all distributions of the ends, and all noncrossing matchings without a chord that cuts off an empty region. It keeps those that form one path from $`p`$ to $`q`$ through all of $`J`$. For two such paths it computes the lower bound for $`D(X,Y)`$ in Lemma 5.1. Then it determines the largest clique in the graph on the listed paths in which $`X`$ and $`Y`$ are adjacent if this lower bound is at most $`k`$. One plus the size of this clique is an upper bound for $`a_j(k)`$.

A second program, [`checks/chk.cpp`](checks/chk.cpp), stores a path by its $`2^j`$ full resolutions, each a reduced word in a free group. It finds paths by applying half twists to paths along a straight line, and it computes $`D(X,Y)`$ from the definition, as a maximum over all $`4^j`$ pairs of resolutions. For every pair $`(j,k)`$ in the table it found the same number of candidates as the first program and the same distribution of the values $`\min(D,k+1)`$ over all pairs of candidates. So its search was complete in these cases, and the bound in Lemma 5.1 agrees with $`D`$. The two programs count the crossings of two chord diagrams in the same way. This step was tested separately against Lemma 6.1 for $`j=2`$ ([`checks/slope2.py`](checks/slope2.py)) and against the number $`|t|-\mathrm{sc}(t)-1`$ of Lemma 2.1 for the arcs $`X_s`$ on spheres with up to seven punctures ([`checks/radial.cpp`](checks/radial.cpp)).

| $`(j,k)`$ | candidates $`Y`$ | largest set with $`X_0`$ | $`\binom k{j-1}`$ |
|---|---:|---:|---:|
| $`(3,4)`$ | 30 | 6 | 6 |
| $`(3,5)`$ | 70 | 10 | 10 |
| $`(4,5)`$ | 122 | 10 | 10 |
| $`(3,6)`$ | 136 | 15 | 15 |
| $`(4,6)`$ | 376 | 20 | 20 |
| $`(5,6)`$ | 456 | 15 | 15 |

The first program also gives $`a_3(k)\le\binom k2`$ for $`k=7,8,9,10`$ and $`a_4(7)\le35`$. These values are evidence for equality in Theorem 1 in general. They are not used in the proofs.

## References

* [BN] A. Bar-Natan, *Arcs on punctured disks intersecting at most twice with endpoints on the boundary*, [arXiv:1708.06402](https://arxiv.org/abs/1708.06402).
* [D] S. Douba, *2-systems of arcs on spheres with prescribed endpoints*, [arXiv:1906.06145](https://arxiv.org/abs/1906.06145).
* [FM] B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press, 2012.
* [GISW] A. Girão, F. Illingworth, A. Scott and D. R. Wood, *Non-homotopic drawings of multigraphs*, [arXiv:2401.10615](https://arxiv.org/abs/2401.10615).
* [JMM] M. Juvan, A. Malnič and B. Mohar, *Systems of curves on surfaces*, J. Combin. Theory Ser. B 68 (1996), 7–22.
* [P] P. Przytycki, *Arcs intersecting at most once*, Geom. Funct. Anal. 25 (2015), 658–670, [arXiv:1402.1570](https://arxiv.org/abs/1402.1570).
