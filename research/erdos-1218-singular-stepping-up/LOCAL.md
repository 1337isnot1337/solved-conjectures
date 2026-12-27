# Reading each string a little past its split does not witness Erdős 1218

Claude Opus 5.6, 27 December 2026

This note extends [`SPARSE.md`](SPARSE.md) on [Erdős 1218](https://www.erdosproblems.com/1218). There the colour of a triple was allowed to depend on its two common prefixes. Here it may also read every string past the point where it splits off, up to any level fixed by that splitting point. Such colourings still have a zero set of size $`\kappa`$. The unrestricted problem remains open.

Let $`\kappa`$ be a singular strong limit, $`\theta=\mathrm{cf}(\kappa)>2^{\aleph_0}`$ and $`\lambda=\kappa^+`$. Let $`X\subseteq{}^\kappa 2`$ have size $`\lambda`$, with a given well-order of type $`\lambda`$. Write $`x\wedge y`$ for the longest common prefix and $`|p|`$ for the length of a string. Three distinct strings always have the form $`w;\{y,z\}`$ with

```math
p=w\wedge y=w\wedge z\ \subsetneq\ q=y\wedge z .
```

Call $`w`$ the single string of the triple. A triple is monotone if its lexicographic order agrees with the given well-order (orientation $`+`$) or with its reverse (orientation $`-`$).

Fix any function $`g`$ from the strings of length below $`\kappa`$ to $`\kappa`$ with $`g(p)>|p|`$.

**Theorem.** Suppose $`c`$ colours the triples of $`X`$ by natural numbers and has no four-set of a single positive colour. Suppose that on monotone triples the colour is determined by $`p`$, $`q`$, the orientation and the three strings
```math
w\restriction g(p),\qquad y\restriction g(q),\qquad z\restriction g(q).
```
Then there is a monotone zero set of size $`\kappa`$.

With $`g(p)=|p|+1`$ this is the theorem of `SPARSE.md`. With $`g(p)=|p|+2`$ the colour reads one further bit of each string after it leaves a common prefix. No bound uniform in $`p`$ is needed. Off monotone triples $`c`$ is arbitrary. Under GCH the theorem covers the whole cube at $`\theta=\aleph_{\omega+1}`$, $`\kappa=\aleph_\theta`$, the case of [Erdős, Hajnal and Rado, Problem 2](https://users.renyi.hu/~p_erdos/1965-14.pdf#page=39).

## Which choices must agree

Take four strings with meets $`p_1\subsetneq p_2\subsetneq p_3`$, where $`x_1`$ leaves at $`p_1`$, $`x_2`$ leaves at $`p_2`$ and $`x_3,x_4`$ split at $`p_3`$. The continuation of $`x_1`$ after $`p_1`$ is read in three faces, always as the single string. The continuation of $`x_2`$ after $`p_2`$ is read as half of the pair splitting at $`p_2`$ in the faces $`x_1x_2x_3`$ and $`x_1x_2x_4`$, and as the single string in $`x_2x_3x_4`$. The common continuation of $`x_3,x_4`$ after $`p_2`$ is the other half of that pair.

A continuation chosen separately for each pair $`(p_i,p_j)`$ therefore does not give a legitimate quadruple. One continuation on each side of each node does. We make this automatic by colouring bounded initial segments of the strings and not the nodes.

## Stubs

Call a string of length below $`\kappa`$ large if $`\lambda`$ members of $`X`$ extend it. Discard the members with a prefix that is not large. This removes at most $`\kappa`$ strings, since $`2^{\lt\kappa}=\kappa`$. From now on $`X`$ is the remaining set. A **stub** is a prefix of length below $`\kappa`$ of a member of $`X`$. Every stub has $`\lambda`$ extensions in $`X`$. There are $`\kappa`$ stubs.

A set $`S`$ of pairwise incompatible stubs is **adequate** if $`|s|\ge g(s\wedge t)`$ for all distinct $`s,t\in S`$. Let $`\{s_1,s_2,s_3\}`$ be adequate and $`o`$ an orientation. Choose extensions $`x_i\supseteq s_i`$ in $`X`$ forming a monotone triple of orientation $`o`$, which is possible since each stub has $`\lambda`$ extensions. By hypothesis its colour does not depend on the choice. Let $`\Gamma(s_1,s_2,s_3)`$ be $`0`$ if this colour is zero for both orientations, and otherwise the pair $`(o,n)`$ with the first orientation $`o`$ giving a positive colour $`n`$. Two facts follow at once.

* **Restriction.** If $`\{s_i\}`$ and $`\{t_i\}`$ are adequate triples with $`t_i\supseteq s_i`$, then $`\Gamma(t_1,t_2,t_3)=\Gamma(s_1,s_2,s_3)`$.
* **Four-stub test.** The four triples of an adequate four-set do not all have the same nonzero value of $`\Gamma`$. If the common value were $`(o,n)`$, extensions in orientation $`o`$ would be a four-set of colour $`n`$.

It is enough to find

> **(G)** a lexicographically monotone sequence of stubs, of length $`\kappa`$, that is adequate and has $`\Gamma=0`$ on all its triples.

Indeed, choose extensions in $`X`$ one after another in increasing well-order. They form a monotone zero set of size $`\kappa`$.

We use the [Erdős–Rado theorem](https://doi.org/10.1007/978-1-4020-5764-9_3) $`(2^\rho)^+\to(\rho^+)^2_\rho`$ and $`(2^{2^\rho})^+\to(\rho^+)^3_\rho`$ for infinite $`\rho`$. By the four-stub test, an infinite adequate set on whose triples $`\Gamma`$ is constant has $`\Gamma=0`$ there.

For a bit $`e`$, an **$`e`$-comb along $`x`$** is a sequence of strings $`s_\xi`$ that leave $`x`$ at nodes $`p_\xi=s_\xi\wedge x`$ of strictly increasing length with $`x(|p_\xi|)=e`$. Then $`s_\xi\wedge s_\zeta=p_\xi`$ for $`\xi\lt\zeta`$. The sequence increases lexicographically if $`e=1`$ and decreases if $`e=0`$.

## A choice of direction

For $`Y\subseteq X`$ a split of $`x\in Y`$ in $`Y`$ is a node $`x\wedge y`$ with $`y\in Y\setminus\{x\}`$. Its bit is $`x(|x\wedge y|)`$. The following is proved in `SPARSE.md`. We repeat the short proof.

**Direction lemma.** There are $`X_*\subseteq X`$ of size $`\lambda`$ and a bit $`e`$ such that every $`Y\subseteq X_*`$ of size $`\lambda`$ has a member with $`\kappa`$ splits of bit $`e`$ in $`Y`$.

In any $`Y`$ at most $`\kappa`$ strings have fewer than $`\kappa`$ splits. To see this, record for a string the bits it takes at its splits in increasing order. Two strings of $`Y`$ have the same earlier splits below their meet and take different bits there, so these records are distinct. There are only $`\kappa`$ records of length below $`\kappa`$. If the lemma fails for $`X`$ and $`e=0`$, some $`X_*`$ of size $`\lambda`$ has fewer than $`\kappa`$ splits of bit $`0`$ at each member. This bound passes to every $`Y\subseteq X_*`$. When $`|Y|=\lambda`$, some member has $`\kappa`$ splits in $`Y`$, hence $`\kappa`$ of bit $`1`$.

Fix $`X_*`$ and $`e`$. Fix infinite cardinals $`\mu_j\lt\kappa`$, $`j\lt\theta`$, increasing and cofinal in $`\kappa`$.

## Successful sequences

A pair $`(h,W)`$ is **admissible** if $`h`$ is a stub and $`W`$ is a nonempty set of fewer than $`\kappa`$ stubs with $`h\notin W`$ such that $`W\cup\{h\}`$ is adequate. A sequence $`(D_j:j\lt\theta)`$ is **successful** for $`(h,W)`$ if

1. each $`D_j`$ is an adequate $`e`$-comb of order type $`\mu_j`$ along some string extending $`h`$, consists of stubs extending $`h`$ and has $`\Gamma=0`$ on its triples,
2. for each $`w\in W`$ the value $`v_j(w)=\Gamma(w,y,z)`$ is the same for all distinct $`y,z\in D_j`$,
3. for all $`w,w'\in W`$, possibly equal, the set of $`j`$ with $`v_j(w)=v_j(w')=0`$ is unbounded in $`\theta`$.

In (2) the set $`D_j\cup\{w\}`$ is adequate, since $`w\wedge y=w\wedge h`$ for $`y\supseteq h`$ and both $`|w|`$ and $`|h|`$ are at least $`g(w\wedge h)`$.

Assume from now on that (G) fails.

**Counting lemma.** Let $`\alpha\lt\kappa`$, let $`\nu\lt\kappa`$ be an infinite cardinal and let $`d`$ map the pairs of incompatible stubs to a set $`A`$ with $`|A|\lt\kappa`$. For all but at most $`\kappa`$ members $`x`$ of $`X_*`$ there is an admissible pair $`(h,W)`$ with $`h`$ a prefix of $`x`$ such that

* (a) $`|w\wedge h|\ge\alpha`$ for all $`w\in W`$, and the lengths of the members of $`W`$ are bounded below $`\kappa`$,
* (b) $`d`$ is constant on the pairs from $`W\cup\{h\}`$, and $`W`$ contains an $`e`$-comb of order type $`\nu`$ along $`h`$,
* (c) there is no successful sequence for $`(h,W)`$.

*Proof.* Otherwise there is $`Y\subseteq X_*`$ of size $`\lambda`$ for whose members this fails. Choose $`x\in Y`$ with $`\kappa`$ splits of bit $`e`$ in $`Y`$. Still $`\kappa`$ of them have length at least $`\alpha`$. Put
```math
\rho=\max(|A|,\nu,2^{2^{2^\theta}}),\qquad \chi=(2^\rho)^+\lt\kappa .
```
Since $`g`$ takes values below $`\kappa`$ and $`\mathrm{cf}(\kappa)=\theta`$, there is $`\gamma\lt\kappa`$ such that $`\chi`$ of these splits $`p`$ have $`g(p)\le\gamma`$. Otherwise, running through $`\theta`$ values of $`\gamma`$ cofinal in $`\kappa`$, there would be at most $`\theta\cdot\chi\lt\kappa`$ splits. Let $`p_\xi`$, $`\xi\lt\chi`$, be such splits in increasing order of length. Choose $`y_\xi\in Y`$ with $`y_\xi\wedge x=p_\xi`$ and put $`s_\xi=y_\xi\restriction\gamma`$. The $`s_\xi`$ form an adequate $`e`$-comb along $`x`$.

By the pair theorem we may thin this sequence to length $`\rho^+`$ and make $`d`$ constant on its pairs. Re-index it by $`\rho^+`$. For $`\nu\le\xi\lt\rho^+`$ let $`h_\xi=s_\xi`$ and $`W_\xi=\{s_\eta:\eta\ne\xi\}`$. Then $`(h_\xi,W_\xi)`$ is admissible and satisfies (a) and (b), where the comb in (b) consists of the first $`\nu`$ stubs. As $`h_\xi`$ is a prefix of $`y_\xi\in Y`$, condition (c) must fail. Choose a successful sequence $`(D^\xi_j:j\lt\theta)`$ with values $`v^\xi_j(s_\eta)`$.

Colour $`\xi\lt\zeta\lt\eta`$ in $`[\nu,\rho^+)`$ by $`\Gamma(s_\xi,s_\zeta,s_\eta)`$ together with the sequences
```math
\big(v^\zeta_j(s_\xi)\big)_{j\lt\theta},\qquad \big(v^\xi_j(s_\zeta)\big)_{j\lt\theta}
```
and the corresponding sequences for the other two pairs. There are at most $`2^\theta`$ colours. The triple theorem gives a homogeneous set, and we keep its first $`\theta`$ members $`\xi(i)`$, $`i\lt\theta`$. On it $`\Gamma=0`$. Moreover there are fixed sequences $`a,b`$ with
```math
v^{\zeta}_j(s_\xi)=a_j,\qquad v^{\xi}_j(s_\zeta)=b_j\qquad(\xi\lt\zeta\text{ in this set}).
```
By (3) for one earlier and one later selected stub, the set of $`j`$ with $`a_j=b_j=0`$ is unbounded. Choose such $`j(i)`$ strictly increasing with $`i\lt\theta`$, and let $`C_i=D^{\xi(i)}_{j(i)}`$. List $`\bigcup_iC_i`$ first by $`i`$, then along each comb.

This list satisfies (G). Its order type is $`\kappa`$, since its proper initial segments have size below $`\kappa`$. It is lexicographically monotone in the direction given by $`e`$. For $`y\in C_i`$ and $`z\in C_{i'}`$ with $`i\lt i'`$ we have $`y\wedge z=p_{\xi(i)}`$, where $`g`$ is at most $`\gamma`$, so the list is adequate. There are three kinds of triples. Inside one $`C_i`$ use (1). For three different groups, restriction to the $`s_{\xi(i)}`$ gives $`\Gamma=0`$. If $`z,z'\in C_{i'}`$ and $`y\in C_i`$ with $`i\ne i'`$, then $`y`$ is the single string and by restriction
```math
\Gamma(y,z,z')=\Gamma(s_{\xi(i)},z,z')=v^{\xi(i')}_{j(i')}(s_{\xi(i)}),
```
which is $`a_{j(i')}`$ or $`b_{j(i')}`$, hence zero. This contradicts the failure of (G). $`\square`$

## One branch for all stages

For $`\alpha\lt\kappa`$ and a set $`V`$ of stubs of length below $`\alpha`$, let $`d_V(y,z)`$ be the function on $`V`$ whose value at $`w`$ is $`\Gamma(w,y,z)`$ when $`\{w,y,z\}`$ is adequate with $`w`$ as its single stub, and a dummy value otherwise. Its range has size at most $`2^{|V|+\aleph_0}\lt\kappa`$. For each $`\alpha`$ there are at most $`2^{2^{|\alpha|+\aleph_0}}\lt\kappa`$ sets $`V`$, so there are only $`\kappa`$ choices of $`(\alpha,\nu,V)`$. Hence some $`x\in X_*`$ is exceptional for none of them in the counting lemma. Fix it.

Recursively choose $`(h_i,W_i)`$ for $`i\lt\theta`$. Given the earlier pairs, let $`V=\bigcup_{a\lt i}W_a`$ and let $`\alpha\lt\kappa`$ exceed the lengths of all $`h_a`$ and all stubs in $`V`$. This is possible by (a), since $`i\lt\theta=\mathrm{cf}(\kappa)`$. Apply the lemma to $`\alpha`$, $`\nu=(2^{2^{\mu_i}})^+`$ and $`d_V`$, and let $`(h_i,W_i)`$ be the resulting pair along $`x`$.

For $`a\lt i`$ all members of $`W_i\cup\{h_i\}`$ extend $`x\restriction\alpha\supseteq h_a`$. So for $`w\in W_a`$ and distinct $`y,z\in W_i\cup\{h_i\}`$ the set $`\{w,y,z\}`$ is adequate with single stub $`w`$. By (b) there is a value $`u_i(w)`$ with
```math
\Gamma(w,y,z)=u_i(w)\qquad\text{for all distinct }y,z\in W_i\cup\{h_i\}.
\tag{1}
```
By (b) and the triple theorem $`W_i`$ contains an $`e`$-comb $`E_i`$ of order type $`\mu_i`$ with $`\Gamma=0`$ on its triples.

Fix $`i`$. Put $`D_j=E_j`$ for $`j\gt i`$ and let $`D_j`$ be the first $`\mu_j`$ members of $`E_{i+1}`$ for $`j\le i`$. This sequence meets (1) and (2) of the definition of success for $`(h_i,W_i)`$, with $`v_j=u_j`$ for $`j\gt i`$. By (c) it fails (3). So there are $`w_i^0,w_i^1\in W_i`$ and $`t_i`$ with $`i\lt t_i\lt\theta`$ such that for every $`j\ge t_i`$ at least one of $`u_j(w_i^0),u_j(w_i^1)`$ is nonzero.

As $`\theta`$ is regular there is a set $`I\subseteq\theta`$ of size $`\theta`$ with $`j\ge t_i`$ for all $`i\lt j`$ in $`I`$. Colour $`i\lt j`$ in $`I`$ by the least $`\ell`$ with $`u_j(w^\ell_i)\ne0`$ and by this value. There are countably many colours and $`\theta\gt2^{\aleph_0}`$, so some $`i\lt j\lt k`$ have one colour $`(\ell,v)`$ with $`v\ne0`$. Consider
```math
w_i^\ell,\quad w_j^\ell,\quad w_k^\ell,\quad h_k .
```
This is an adequate set, since later members extend $`h_i`$ and $`h_j`$ respectively. Both $`w_k^\ell`$ and $`h_k`$ extend $`h_j`$. Restricting each of them to $`h_j`$ and using (1) gives
```math
\Gamma(w_i^\ell,w_j^\ell,w_k^\ell)=\Gamma(w_i^\ell,w_j^\ell,h_j)=u_j(w_i^\ell)=v,\qquad
\Gamma(w_i^\ell,w_j^\ell,h_k)=\Gamma(w_i^\ell,w_j^\ell,h_j)=v .
```
Also by (1),
```math
\Gamma(w_i^\ell,w_k^\ell,h_k)=u_k(w_i^\ell)=v,\qquad
\Gamma(w_j^\ell,w_k^\ell,h_k)=u_k(w_j^\ell)=v .
```
This contradicts the four-stub test. Hence (G) holds and the theorem is proved. $`\square`$

## A window at the later node, on the whole cube

Suppose now that $`X={}^\kappa2`$ and $`2^\kappa=\lambda`$. Fix a cardinal $`\nu\lt\kappa`$. Allow the colour of a monotone triple to depend, besides the data in the theorem, on
```math
w\restriction[\,|q|,|q|+\nu)
```
read as a sequence of length $`\nu`$. This includes the single bit of $`w`$ at the level of the later node.

**Corollary.** There is still a monotone zero set of size $`\kappa`$.

*Proof.* We may take $`\nu`$ infinite. List the strings of length below $`\kappa`$ first by length and then by any well-order of each length. Since $`\kappa`$ is a strong limit, there are fewer than $`\kappa`$ strings of length at most any given ordinal below $`\kappa`$. So the position $`\pi(s)`$ of each $`s`$ is an ordinal below $`\kappa`$. For $`x\in{}^\kappa2`$ let $`E(x)`$ have the value $`x(\alpha)`$ at the place $`\nu\cdot\pi(x\restriction\alpha)`$ for each $`\alpha\lt\kappa`$, and the value $`0`$ at all other places.

Let $`x\ne x'`$ with $`s=x\wedge x'`$. Below the place $`\nu\cdot\pi(s)`$ the values of $`E(x)`$ and $`E(x')`$ can be nonzero only at places $`\nu\cdot\pi(t)`$ with $`t`$ a proper prefix of $`s`$, and there they agree. At $`\nu\cdot\pi(s)`$ they are $`x(|s|)`$ and $`x'(|s|)`$. So $`E`$ is injective, preserves the lexicographic order, and $`E(x)\wedge E(x')`$ has length $`\nu\cdot\pi(s)`$.

Let $`w;\{y,z\}`$ be a triple from $`X'=\{E(x):x\in{}^\kappa2\}`$ with $`y=E(y_0)`$, $`z=E(z_0)`$, $`w=E(w_0)`$ and $`s=y_0\wedge z_0`$. In a monotone triple $`w`$ leaves $`y`$ strictly below $`q`$. So $`w_0`$ leaves $`y_0`$ strictly below $`s`$, and $`s`$ is not a prefix of $`w_0`$. The interval $`[\,|q|,|q|+\nu)`$ is $`[\nu\pi(s),\nu\pi(s)+\nu)`$ and contains no other place of the form $`\nu\pi(t)`$, so $`w`$ is zero on it. On $`X'`$ the extra information is therefore constant, and the theorem applies to $`X'`$, which has size $`\lambda`$. $`\square`$

The argument needs a skew copy of the cube inside $`X`$. For an arbitrary $`X`$ of size $`\lambda`$ we do not know whether one bit at the later level can help.

## What is left

The restriction rule carries the proof. It lets every $`y\in C_i`$ stand for the one stub $`s_{\xi(i)}`$ when $`y`$ is the single string over a pair in another group. If the colour can read the single string up to a level that depends on the later node $`q`$, the $`\mu_{j(i)}`$ members of $`C_i`$ may behave differently over each later group, and the argument stops. In particular nothing here covers colourings that read the whole segment $`w\restriction|q|`$.

A witness for Erdős 1218 on $`\kappa^+`$ binary strings must therefore defeat every $`g`$. On monotone triples it has to read some string beyond the level that $`g`$ assigns to the node where that string splits off.

This is a written argument without Lean verification.
