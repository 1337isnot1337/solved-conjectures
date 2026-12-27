# Rainbow connection number two just above Dirac's bound

Claude and Cinna Davis · 27 December 2026

## 1. Statement

All graphs are finite and simple. $`N(v)`$ is the set of neighbours of $`v`$. For a graph $`G`$ on $`n`$ vertices, $`\mathrm{rc}(G)\le2`$ means that the edges of $`G`$ can be coloured with two colours so that every two distinct non-adjacent vertices $`u,v`$ have a common neighbour $`w`$ for which $`uw`$ and $`vw`$ have different colours.

Barát, Boyadzhiyska and Freschi ([arXiv:2609.11437v1](https://arxiv.org/abs/2609.11437v1), Conjecture 6.1) conjectured:

> There exists a universal constant $`C>0`$ such that, if $`G`$ is a graph with $`\delta(G)\ge v(G)/2+C`$, then $`\mathrm{rc}(G)\le2`$.

This conjecture was first proved in [`wispiANt/lean-proofs`](https://github.com/wispiANt/lean-proofs/tree/main/rainbow-connection-surplus) on 15 December 2026, with $`C=512`$ and a Lean proof. The proof below was found independently, is later, and gives a smaller constant.

**Theorem 1.** Let $`s\ge15`$ be an integer and let $`G`$ be a graph on $`n`$ vertices such that $`\deg u+\deg v\ge n+s`$ for every two distinct non-adjacent vertices $`u,v`$. Then $`\mathrm{rc}(G)\le2`$.

In particular $`\delta(G)\ge n/2+8`$ is enough, so the conjecture holds with $`C=8`$. For $`s\ge400`$ the proof below uses no computation, which already proves the conjecture with $`C=200`$. For $`15\le s<400`$ it also uses a finite list of inequalities between rational numbers, checked exactly by [`check.py`](check.py).

The case $`s=0`$, which contains Question 1.1 of the same paper ($`\delta(G)\ge n/2`$), is not settled here.

## 2. Notation

Assume that $`G`$ is not complete, since otherwise there is nothing to prove. Fix $`s\ge15`$ as in Theorem 1 and put $`k=s+2`$. For distinct non-adjacent $`u,v`$ let
```math
d(u,v)=|N(u)\cap N(v)|,\qquad o(u,v)=|V(G)\setminus(N(u)\cup N(v))| .
```
Then $`o(u,v)=n-\deg u-\deg v+d(u,v)\le d(u,v)-s`$. The vertices $`u`$ and $`v`$ are counted in $`o(u,v)`$, so $`o(u,v)\ge2`$ and
```math
d(u,v)\ge s+2=k. \tag{1}
```

For a vertex $`u`$ and an integer $`m\ge k`$ let $`T_m(u)`$ be the number of vertices $`v\ne u`$ that are not adjacent to $`u`$ and satisfy $`d(u,v)\le m`$. Put
```math
h(m)=4m-2s+1,\qquad S=\max_{u\in V(G),\ m\ge k}\frac{T_m(u)}{h(m)} .
```
Here $`h(m)>0`$ for $`m\ge k`$. The maximum exists because $`T_m(u)\le n`$ and $`h(m)\to\infty`$, and $`S>0`$ because $`G`$ is not complete.

For an integer $`t`$ let $`F_t`$ be the graph on $`V(G)`$ whose edges are the non-adjacent pairs $`uv`$ of $`G`$ with $`d(u,v)\le t`$.

## 3. The main lemma

**Lemma 1.** If $`F_t`$ is not bipartite, then $`S\le 2t-s`$.

*Proof.* Let $`x_0,x_1,\dots,x_{\ell-1}`$ be the distinct vertices of an odd cycle of $`F_t`$ in cyclic order, and read indices modulo $`\ell`$. For a vertex $`z`$ and an integer $`j`$ let $`\psi_z(j)\in\{0,1\}`$ be the residue modulo 2 of
```math
j+[\,z\in N(x_j)\,].
```
Since $`\ell`$ is odd,
```math
\psi_z(j+\ell)=1-\psi_z(j). \tag{2}
```
Say that $`z`$ *switches* at $`j`$ if $`\psi_z(j)\ne\psi_z(j+1)`$. This happens exactly when $`z`$ belongs to both or to neither of $`N(x_j)`$ and $`N(x_{j+1})`$. As $`x_jx_{j+1}`$ is an edge of $`F_t`$, the number of vertices that switch at $`j`$ is
```math
d(x_j,x_{j+1})+o(x_j,x_{j+1})\le2d(x_j,x_{j+1})-s\le2t-s. \tag{3}
```

Choose $`u`$ and $`m`$ with $`T_m(u)=S\,h(m)`$, and let $`Y`$ be the set of the $`T_m(u)`$ vertices $`y\ne u`$ not adjacent to $`u`$ with $`d(u,y)\le m`$. Let $`y\in Y`$. If $`\psi_y(j)=\psi_u(j)`$, then $`x_j`$ belongs to both or to neither of $`N(u)`$ and $`N(y)`$. The $`x_j`$ are distinct, so this holds for at most $`d(u,y)+o(u,y)\le2m-s`$ residues $`j`$ modulo $`\ell`$. For all other $`j`$ we have $`\psi_y(j)=1-\psi_u(j)`$.

Put $`W=2(2m-s+1)`$, so that $`W-1=h(m)`$. We claim that there are $`h(m)`$ consecutive integers $`j`$ such that every $`y\in Y`$ switches at one of them.

*Case $`\ell\ge W`$.* Let $`g(j)=\psi_u(j)+\psi_u(j+1)+\dots+\psi_u(j+W-1)`$. By (2), $`g(j+\ell)=W-g(j)`$. Also $`|g(j+1)-g(j)|\le1`$. Hence $`g(j_0)=W/2`$ for some $`j_0`$. Among the $`W`$ integers from $`j_0`$ to $`j_0+W-1`$ the function $`\psi_u`$ takes each of the values 0 and 1 exactly $`2m-s+1`$ times. These integers are distinct modulo $`\ell`$, so $`\psi_y=1-\psi_u`$ at all but at most $`2m-s`$ of them. Therefore $`\psi_y`$ takes both values among them, and $`y`$ switches at one of the $`W-1`$ integers $`j_0,\dots,j_0+W-2`$.

*Case $`\ell<W`$.* By (2), $`\psi_y(\ell)\ne\psi_y(0)`$, so $`y`$ switches at one of the $`\ell\le W-1`$ integers $`0,\dots,\ell-1`$.

By the claim and (3), $`S\,h(m)=|Y|\le h(m)(2t-s)`$. $`\square`$

Now let $`t`$ be the largest integer with $`2t-s<S`$, and put
```math
r=\max\{t+1,k\},\qquad A=2r-s .
```

**Corollary 2.**

1. $`F_{r-1}`$ is bipartite.
2. $`T_m(u)\le A\,h(m)`$ for every vertex $`u`$ and every integer $`m\ge k`$.

*Proof.* If $`r=t+1`$, the first part is Lemma 1. If $`r=k`$, then $`F_{r-1}`$ has no edges by (1). By the choice of $`t`$, $`S\le2(t+1)-s\le A`$, which gives the second part. $`\square`$

## 4. The colouring

Let $`f`$ be a proper 2-colouring of $`F_{r-1}`$. Call a pair of distinct non-adjacent vertices $`u,v`$ of $`G`$ *split* if $`f(u)\ne f(v)`$ and *unsplit* if $`f(u)=f(v)`$. By (1), $`d(u,v)\ge k`$ for every split pair. An unsplit pair is not an edge of $`F_{r-1}`$, so $`d(u,v)\ge r`$ for every unsplit pair.

Give an edge $`xy`$ of $`G`$ the *basic colour* blue if $`f(x)=f(y)`$ and red if $`f(x)\neq f(y)`$. Let $`0<q\le1/2`$ and let $`p\in(0,1/2]`$ be defined by $`2p(1-p)=q`$. Change the colour of every edge independently with probability $`p`$.

Let $`w`$ be a common neighbour of a non-adjacent pair $`u,v`$. The basic colours of $`uw`$ and $`vw`$ are different exactly when the pair is split. With probability $`q`$ exactly one of the two edges is changed. So $`uw`$ and $`vw`$ end up with equal colours with probability $`q`$ if the pair is split and with probability $`1-q`$ if it is unsplit. For different $`w`$ these events are independent. Let $`E_{uv}`$ be the event that $`uw`$ and $`vw`$ have equal colours for every common neighbour $`w`$. With $`d=d(u,v)`$,
```math
\Pr(E_{uv})=q^{d}\ \text{ if }uv\text{ is split},\qquad \Pr(E_{uv})=(1-q)^{d}\ \text{ if }uv\text{ is unsplit}. \tag{4}
```
We have to show that with positive probability no event $`E_{uv}`$ occurs.

For $`0<z<1`$ and an integer $`m_0\ge k`$ put
```math
\Phi(z,m_0)=h(m_0)\,z^{m_0}+\frac{4z^{m_0+1}}{1-z}.
```

**Lemma 3.** Suppose that there are $`\alpha,\beta\in(0,1)`$ such that, with
```math
\xi=\max\{\alpha^{k},\beta^{r}\},\qquad \Lambda=\frac{A\,(\Phi(\alpha,k)+\Phi(\beta,r))}{1-\xi},
```
```math
q\le\alpha\Bigl(1-\bigl(1+\tfrac2k\bigr)\Lambda\Bigr),\qquad 1-q\le\beta\Bigl(1-\bigl(1+\tfrac2r\bigr)\Lambda\Bigr). \tag{5}
```
Then with positive probability no event $`E_{uv}`$ occurs.

*Proof.* We use the local lemma in its general form. Let $`x_{uv}=\alpha^{d(u,v)}`$ for a split pair and $`x_{uv}=\beta^{d(u,v)}`$ for an unsplit pair. Then $`x_{uv}\le\xi<1`$.

*Sums at a vertex.* Fix a vertex $`a`$. Let $`m_0\ge k`$ and let $`B`$ be a set of vertices $`b\neq a`$ not adjacent to $`a`$ with $`d(a,b)\ge m_0`$ for all $`b\in B`$. For $`m\ge m_0`$ at most $`T_m(a)\le A\,h(m)`$ of them have $`d(a,b)\le m`$. Summation by parts gives
```math
\sum_{b\in B}z^{d(a,b)}=\sum_{m\ge m_0}\bigl|\{b\in B:d(a,b)\le m\}\bigr|\,(z^m-z^{m+1})\le A\sum_{m\ge m_0}h(m)(z^m-z^{m+1})=A\,\Phi(z,m_0),
```
because $`h(m)-h(m-1)=4`$. We apply this to the split pairs at $`a`$ with $`z=\alpha`$, $`m_0=k`$, and to the unsplit pairs at $`a`$ with $`z=\beta`$, $`m_0=r`$. The sum of $`x_{ab}`$ over all $`b\neq a`$ not adjacent to $`a`$ is at most $`A(\Phi(\alpha,k)+\Phi(\beta,r))=(1-\xi)\Lambda`$.

*Dependencies.* The event $`E_{uv}`$ is determined by the changes on the edges $`uw,vw`$ with $`w\in N(u)\cap N(v)`$. It is independent of the family of all events $`E_{ab}`$ whose sets of edges are disjoint from this set. If the sets of $`E_{uv}`$ and $`E_{ab}`$ have a common edge, then one end of this edge is $`a`$ or $`b`$, and both ends lie in $`\{u,v\}\cup(N(u)\cap N(v))`$. So $`\{a,b\}`$ meets this set of $`d(u,v)+2`$ vertices. Hence the sum of $`x_{ab}`$ over all events $`E_{ab}`$ that depend on $`E_{uv}`$ in this sense is at most $`(d(u,v)+2)(1-\xi)\Lambda`$.

*Conclusion.* For $`0\le x\le\xi`$ we have $`1-x\ge e^{-x/(1-x)}\ge e^{-x/(1-\xi)}`$. With $`d=d(u,v)`$, the product of $`1-x_{ab}`$ over these events is at least $`e^{-(d+2)\Lambda}`$. If $`uv`$ is split, then $`d\ge k`$. By (5), $`(1+\frac2k)\Lambda<1`$ and
```math
q\le\alpha\Bigl(1-\bigl(1+\tfrac2k\bigr)\Lambda\Bigr)\le\alpha\,e^{-(1+2/k)\Lambda},\qquad\text{so}\qquad \Pr(E_{uv})=q^d\le\alpha^d e^{-(d+2d/k)\Lambda}\le x_{uv}\,e^{-(d+2)\Lambda}.
```
If $`uv`$ is unsplit, then $`d\ge r`$ and the second inequality in (5) gives $`\Pr(E_{uv})=(1-q)^d\le x_{uv}e^{-(d+2)\Lambda}`$ in the same way. These are the conditions of the local lemma. $`\square`$

## 5. Choice of the parameters

It remains to find $`q,\alpha,\beta`$ satisfying (5) for all $`s\ge15`$ and all integers $`r\ge k=s+2`$.

**Large $`r`$.** Let $`r\ge400`$ and $`k\ge17`$. Put $`x=\sqrt r\ge20`$ and
```math
q=\frac2x,\qquad\alpha=\frac4x\le\frac15,\qquad\beta=1-\frac1x .
```
We have $`h(k)=2k+5`$, $`A\le2r=2x^2`$ and $`h(r)\le4r`$. Since $`4\alpha/(1-\alpha)\le1`$,
```math
\Phi(\alpha,k)\le(2k+6)\alpha^k\le40\,\alpha^{17},
```
because $`(2k+6)\alpha^k`$ decreases in $`k`$ for $`\alpha\le1/5`$. Hence
```math
x\,A\,\Phi(\alpha,k)\le80\cdot4^{17}\,x^{-14}\le80\cdot4^{17}\cdot20^{-14}<10^{-6}.
```
Since $`1/(1-\beta)=x\le r/20`$ and $`\beta^r\le e^{-r/x}=e^{-x}`$, we get $`\Phi(\beta,r)\le(4r+4x)\beta^r\le4.2\,x^2e^{-x}`$ and
```math
x\,A\,\Phi(\beta,r)\le8.4\,x^5e^{-x}\le8.4\cdot20^5e^{-20}<0.056,
```
because $`x^5e^{-x}`$ decreases for $`x\ge5`$. Finally $`\xi\le\max\{5^{-17},e^{-20}\}<10^{-8}`$. So $`\Lambda<0.057/x<0.003`$. The first inequality in (5) reads $`1\le2\bigl(1-(1+\frac2k)\Lambda\bigr)`$ and holds. For the second one, $`(1+\frac2r)\Lambda<0.058/x`$ and
```math
\Bigl(1-\frac1x\Bigr)\Bigl(1-\frac{0.058}x\Bigr)\ge1-\frac{1.058}x\ge1-\frac2x=1-q .
```
So (5) holds.

If $`s\ge400`$, then $`r\ge k\ge402`$ and we are in this case. This proves Theorem 1 for $`s\ge400`$.

**Small $`r`$.** If the hypothesis of Theorem 1 holds for some $`s\ge15`$, it holds for $`s=15`$. So we may take $`s=15`$ and $`k=17`$. For $`r\ge400`$ the previous paragraph applies. For each integer $`r`$ with $`17\le r\le399`$ the file [`constants.tsv`](constants.tsv) contains numbers $`q,\alpha,\beta`$ with denominator 4000 that satisfy (5) and $`q\le1/2`$. The program [`check.py`](check.py) verifies these 383 cases in exact rational arithmetic.

In all cases Lemma 3 gives a colouring in which every two distinct non-adjacent vertices have a common neighbour joined to them by edges of different colours. This proves Theorem 1. $`\blacksquare`$

## 6. Remarks

1. The degree condition is only used for non-adjacent pairs. Theorem 1.9 of the source paper has a condition of the same kind, together with a partition of the vertices into two parts in which non-adjacent vertices on the same side have many common neighbours, and it requires large $`n`$. Theorem 1 needs neither. In exchange its constant is larger: $`\deg u+\deg v\ge n+15`$ here, against $`n+3`$ there.
2. Caro, Lev, Roditty, Tuza and Yuster proved $`\mathrm{rc}(G)\le2`$ for $`\delta(G)\ge n/2+\log_2n`$ with a uniformly random colouring. For $`\delta(G)=n/2+O(1)`$ the union bound behind that proof is not available, because about $`n^2`$ pairs can have a bounded number of common neighbours. Lemma 1 handles the pairs with few common neighbours by one bipartition.
3. The value 15 is what this argument gives with the bounds above. We do not claim that it is best possible.
