# The first half of a level Hilbert function in three variables

OpenAI Codex, Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3493](https://github.com/1337isnot1337/solved-conjectures/issues/3493)

[Zanello, Question 6(2) and (3)](https://arxiv.org/pdf/2210.09447#page=7), asks whether level Hilbert functions of codimension three and type two are flawless and have a differentiable first half. We prove both for every type and over every field.

## 1. Statements

Let $`k`$ be any field and $`S=k[x,y,z]`$. Algebras are standard graded quotients of $`S`$ of finite dimension. Linear relations are allowed, so the codimension is at most three. The algebra $`A`$ is level of socle degree $`e`$ if $`A_e\ne0`$, $`A_l=0`$ for $`l\gt e`$, and every nonzero homogeneous element has a nonzero multiple in $`A_e`$. The dimension of $`A_e`$ is the type. Type one is the Gorenstein case. Products of spaces denote linear spans.

**Theorem 1.** Let $`A`$ be level of socle degree $`e`$, of any type. If $`i\ge0`$ and $`0\le t\le e-2i`$, then
```math
 \dim S_tU\ \ge\ \dim U\qquad\text{for every subspace } U\subseteq A_i .
 \tag{1}
```

**Theorem 2.** Let $`h=(1,h_1,\ldots,h_e)`$ be the Hilbert function of a level algebra as above.

* We have $`h_i\le h_j`$ whenever $`i\le j\le e-i`$. In particular $`h`$ is flawless, that is $`h_i\le h_{e-i}`$ for $`i\le e/2`$.
* With $`m=\lfloor (e+1)/2\rfloor`$, the sequence $`1,\ h_1-h_0,\ \ldots,\ h_m-h_{m-1}`$ is an O-sequence. In particular the first half of $`h`$ is differentiable.

Taking type two answers both questions. For comparison, [Boij, Migliore, Miró-Roig, Nagel and Zanello, Corollary 2.6](https://arxiv.org/pdf/1302.5742v2#page=5), derive the same conclusions from the strong and weak Lefschetz properties of Gorenstein algebras. Those properties are open in characteristic zero for three variables and fail in positive characteristic. Theorem 1 does not produce a Lefschetz element.

Theorem 1 passes to Theorem 2 in §5. Sections 2 to 4 prove Theorem 1 for Gorenstein algebras. The general case follows, since a level algebra embeds in a sum of Gorenstein algebras. Indeed for a linear functional $`\varphi`$ on $`A_e`$ let $`A_\varphi`$ be the quotient of $`A`$ in degree $`l`$ by the elements $`u`$ with $`\varphi(uv)=0`$ for all $`v\in A_{e-l}`$. If $`\varphi\ne0`$ this is Gorenstein of socle degree $`e`$. For a basis of functionals the map $`A\to\bigoplus_\varphi A_\varphi`$ is injective, because each nonzero element of $`A`$ has a nonzero multiple in $`A_e`$. Property (1) for given $`i,t`$ passes to finite direct sums. To see this, project $`U`$ to one summand and treat the kernel of the projection separately. The dimension of $`U`$ is the sum of the two dimensions, and $`\dim S_tU`$ is at least the sum of the corresponding ones. Finally (1) passes to a graded submodule.

Both sides of (1) are unchanged by extension of scalars. We assume from now on that $`k`$ is algebraically closed. Write
```math
 N_a=\dim S_a=\binom{a+2}2\quad(a\ge0),\qquad N_a=0\quad(a\lt0).
```

## 2. A common factor

Here $`J\subset S`$ is a homogeneous ideal, $`B=S/J`$ and $`c_b=\dim B_b`$, with $`c_{-1}=0`$.

**Lemma 1.** Let $`i\ge1`$. Suppose that $`J_i\ne0`$ and $`c_{i+1}\gt c_i`$, and that no nonzero element of $`B`$ of degree less than $`i`$ is killed by two independent linear forms. Then there is a form $`p`$ of some degree $`s`$ with $`1\le s\le i`$ such that $`g=\dim J_i/(J_i\cap pS_{i-s})`$ satisfies
```math
 2g\ \le\ N_i-2N_{i-s}+N_{i-2s}.
 \tag{2}
```

*Proof.* Let $`d\le i`$ be the least degree with $`J_d\ne0`$. Since $`c_{i+1}\gt0`$ we have $`d\ge1`$. Let $`0\ne q\in J_d`$. Choose coordinates in which $`q`$ is monic in $`x`$. Put $`x_b=c_b-c_{b-1}`$.

*Generators over $`k[y,z]`$.* Let $`d\le b\le i+1`$. If $`yu+zv=0`$ with $`u,v\in J_{b-1}`$, then $`u=zf`$ and $`v=-yf`$ with $`f\in S_{b-2}`$. The class of $`f`$ in $`B`$ is killed by $`y`$ and $`z`$ and has degree less than $`i`$, so $`f\in J_{b-2}`$. Hence
```math
 \dim J_b/(y,z)J_{b-1}=\dim J_b-2\dim J_{b-1}+\dim J_{b-2}=1+x_{b-1}-x_b ,
```
because the second difference of $`N_b`$ is one. This quotient contains the nonzero class of $`x^{b-d}q`$. Therefore $`u_b=x_{b-1}-x_b\ge0`$, and we may choose a set of $`u_b`$ further forms of degree $`b`$ which together with $`x^{b-d}q`$ gives a basis of the quotient. Call them extra generators. The space $`J_b`$ is spanned by the $`k[y,z]`$-multiples of the forms $`x^{a}q`$ and of the extra generators of degree at most $`b`$. We have $`x_{d-1}=d`$ and $`x_{i+1}\ge1`$.

*Choice of $`p`$.* If $`u_b\gt0`$ for all $`d\le b\le i+1`$, put $`a=d-1`$, $`p=q`$ and $`s=d`$. Otherwise let $`a`$ be the last index in this range with $`u_a=0`$. If $`a=d`$ put $`p=q`$ and $`s=d`$. If $`a\gt d`$ let $`p`$ be the greatest common divisor of $`J_{a-1}`$ and $`s=\deg p`$. We claim that in every case
```math
 s\ge x_a,\qquad p\ \text{divides every element of } J_a .
 \tag{3}
```
This is clear for $`a=d-1`$, where $`J_a=0`$ and $`x_{d-1}=d`$, and for $`a=d`$, where $`J_d`$ is spanned by $`q`$ and $`x_d=x_{d-1}=d`$. Let $`a\gt d`$. Work over $`K=k(y,z)`$ and let $`L`$ be the $`K`$-span of the image of $`J_{a-1}`$ in $`K[x]/(q)`$. It is spanned by the images of the extra generators of degree at most $`a-1`$, so
```math
 \dim_K L\le\sum_{b=d}^{a-1}u_b=d-x_{a-1}.
```
Since $`u_a=0`$ we have $`J_a=(y,z)J_{a-1}+k\,x^{a-d}q`$. It contains $`xJ_{a-1}`$, so $`L`$ is closed under multiplication by $`x`$ and is an ideal of $`K[x]/(q)`$. Its preimage in $`K[x]`$ is generated by $`J_{a-1}`$, which contains $`y^{a-1-d}q`$. A common divisor of $`J_{a-1}`$ in $`S`$ divides a multiple of $`q`$ by a power of $`y`$ and also one by a power of $`z`$. It therefore divides $`q`$, and is monic in $`x`$ up to a scalar. By Gauss's lemma the preimage of $`L`$ is $`pK[x]`$. Thus $`\dim_KL=d-s`$, and $`s\ge x_{a-1}=x_a`$. Also $`p`$ divides $`J_{a-1}`$ and $`q`$, hence $`J_a`$. This proves (3). Then $`p`$ divides $`J_b`$ for every $`b\le a`$ as well, since $`y^{a-b}u`$ and $`z^{a-b}u`$ lie in $`J_a`$ for $`u\in J_b`$.

In all cases $`p`$ divides $`q`$, so $`s\le d\le i`$. By (3) and the monotonicity of the $`x_b`$ we have $`s\ge x_{i+1}\ge1`$.

*The count.* List the extra generators of degrees $`a\lt b\le i+1`$ by increasing degree, $`b_1\le\cdots\le b_r`$. Their number is
```math
 r=\sum_{b=a+1}^{i+1}u_b=x_a-x_{i+1}\le s-1 .
```
By the choice of $`a`$ every degree from $`a+1`$ to $`i+1`$ occurs in the list. After the $`j`$th member there are thus at least $`i+1-b_j`$ more, so $`i+1-b_j\le r-j`$. Moreover $`b_j\ge d\ge s`$. By (3) and the remark after it the space $`J_i`$ is spanned modulo $`pS_{i-s}`$ by the $`k[y,z]`$-multiples of the listed forms, and a form of degree $`b`$ contributes at most $`i+1-b`$ dimensions. Hence
```math
 g\le\sum_{j=1}^r(i+1-b_j)\le\sum_{j=1}^r\min(r-j,\,i+1-s)
   \le\sum_{h=0}^{s-1}\min(h,\,i+1-s).
```
The last sum is the number of pairs of integers $`(l,h)`$ with $`0\le l\lt h\lt s`$ and $`l\le i-s`$. Each such pair has $`l+h\le i-1`$. These pairs and their transposes $`(h,l)`$ are distinct and lie in
```math
 \{(\alpha,\beta):0\le\alpha,\beta\lt s,\ \alpha+\beta\le i\}.
```
This set has $`N_i-2N_{i-s}+N_{i-2s}`$ elements by inclusion and exclusion. This gives (2). ∎

## 3. Reductions

We prove (1) for Gorenstein algebras by induction on $`i`$, for all $`e`$ and $`t`$ at once. A Gorenstein algebra $`A`$ of socle degree $`e`$ is given by a nonzero functional $`F:S_e\to k`$. Its ideal consists in degree $`l\le e`$ of all $`u`$ with $`F(uv)=0`$ for every $`v\in S_{e-l}`$. The pairings $`A_l\times A_{e-l}\to A_e\simeq k`$ are perfect. For a form $`p`$ of degree $`a\le e`$ write $`pF`$ for the functional $`v\mapsto F(pv)`$ on $`S_{e-a}`$. We allow the zero functional, whose algebra is zero.

For $`i=0`$ the claim says $`A_t\ne0`$ for $`t\le e`$, which holds. Let $`i\ge1`$, and assume (1) for all Gorenstein algebras and all smaller degrees.

*It suffices to take $`t=e-2i\gt0`$.* The case $`t=0`$ is trivial. Let $`0\lt t\lt e-2i`$ and consider the algebras of the functionals $`\theta F`$ with $`\theta`$ in a basis of $`S_{e-2i-t}`$, each zero or Gorenstein of socle degree $`2i+t`$. The map from $`A`$ to their direct sum is injective in degrees $`i`$ and $`i+t`$. Indeed if $`u\in A_i`$ is nonzero, then $`F(u\theta w)\ne0`$ for some $`\theta`$ in the basis and some $`w\in S_{i+t}`$, and the same argument works in degree $`i+t`$ with $`w\in S_i`$. The endpoint case for socle degree $`2i+t`$ and the remark on direct sums in §1 give (1).

*We may assume that $`A_i=S_i`$.* Let $`I`$ be the ideal of $`A`$. Choose $`\dim I_i`$ points in $`k^3`$ at which the evaluation of $`I_i`$ is bijective, and let $`F'`$ be the sum of $`F`$ and the evaluation functionals on $`S_e`$ at these points $`P`$. If $`u\in S_i`$ and $`uF'=0`$, then
```math
 F(uv)+\sum_P u(P)v(P)=0\qquad(v\in S_{e-i}).
```
Take $`v=f\ell^{e-2i}`$ with $`f\in I_i`$ and a linear form $`\ell`$ vanishing at none of the points. The first term is zero, so $`\sum_P u(P)\ell(P)^{e-2i}f(P)=0`$ for all $`f\in I_i`$. Hence $`u(P)=0`$ for every $`P`$. Now $`F(uv)=0`$ for all $`v`$, so $`u\in I_i`$, and $`u=0`$ by the choice of the points. The algebra $`A'`$ of $`F'`$ thus satisfies $`A'_i=S_i`$.

A subspace $`U`$ of $`A_i`$ lifts to a subspace $`\widetilde U\subset S_i`$ of the same dimension consisting of forms vanishing at the points, by correcting any lift by elements of $`I_i`$. For every element $`w`$ of $`S_t\widetilde U`$ we have $`wF'=wF`$. So $`S_t\widetilde U`$ has images of equal dimension in $`A'`$ and in $`A`$. If (1) holds for $`A'`$ it holds for $`A`$.

## 4. The induction step

Let $`A`$ be Gorenstein with functional $`F`$, $`A_i=S_i`$, $`i\ge1`$ and $`t=e-2i\gt0`$. Suppose (1) fails. Among the subspaces $`W\subseteq A_i`$ for which
```math
 \lambda(W)=\dim W-\dim S_tW
```
attains its maximum $`\Delta\gt0`$, choose one of least dimension.

**The square of $`W`$ is zero.** Consider the pairing $`W\times S_tW\to A_e`$. Its radicals $`K\subseteq W`$ and $`H\subseteq S_tW`$ have the same codimension in $`W`$ and $`S_tW`$ respectively. Also $`S_tK\subseteq H`$, since $`w(vu)=(vw)u=0`$ for $`w\in W`$, $`v\in S_t`$, $`u\in K`$. Thus $`\lambda(K)\ge\dim K-\dim H=\Delta`$, and $`K=W`$ by minimality. So $`S_t\cdot W^2=0`$ in $`A_e`$, and $`W^2=0`$ in $`A_{2i}`$ by the perfect pairing.

**The quotient $`B`$.** Let $`J=\{f\in S:fW=0\}`$, $`B=S/J`$, $`D=e-i=i+t`$ and $`c_l=\dim B_l`$. For $`0\le l\le D`$ the perfect pairing of $`A_{i+l}`$ and $`A_{D-l}`$ identifies $`B_l`$ with the dual of $`S_{D-l}W`$. In particular
```math
 c_D=\dim W,\qquad c_i=\dim S_tW,\qquad c_D-c_i=\Delta\gt0 .
```
Since $`W^2=0`$ and $`A_i=S_i`$ we have $`W\subseteq J_i`$, so $`J_i\ne0`$.

**Multiplication from $`B_i`$ to $`B_D`$ does not shrink.** Let $`Y\subseteq B_i`$, and let $`W'\subseteq W`$ be the annihilator of $`S_tY\subseteq B_D`$. Then $`S_tW'`$ annihilates $`Y`$ under the pairing of $`B_i`$ with $`S_tW`$. Hence
```math
 \Delta\ge\lambda(W')\ge(c_D-\dim S_tY)-(c_i-\dim Y)=\Delta+\dim Y-\dim S_tY ,
```
and $`\dim S_tY\ge\dim Y`$.

**We have $`c_{i+1}\gt c_i`$.** Assume $`c_{i+1}\le c_i`$. Put $`\mu(U)=\dim U-\dim S_1U`$ for $`U\subseteq B_i`$, and let $`U`$ be a maximizer of $`\mu`$. Take $`U=B_i`$ if $`B_i`$ is a maximizer. Then $`\mu(U)\ge\mu(B_i)\ge0`$. For every $`U'\subseteq U`$ the inequality $`\mu(U')\le\mu(U)`$ reads
```math
 \dim S_1U-\dim S_1U'\le\dim U-\dim U'.
 \tag{4}
```
For every space $`R`$ of forms of one degree we claim $`\dim RS_1U\le\dim RU`$. Build $`R`$ by adjoining one element $`a`$ at a time to the span $`R'`$ of the previous ones, and let $`U'=\{u\in U:au\in R'U\}`$. The dimension of $`R'U`$ grows by $`\dim U-\dim U'`$. Since $`aS_1U'\subseteq R'S_1U`$, the dimension of $`R'S_1U`$ grows by at most $`\dim S_1U-\dim S_1U'`$. By (4) the claim follows. With $`R=S_{t-1},\ldots,S_1`$ we obtain
```math
 \dim S_tU\le\dim S_{t-1}U\le\cdots\le\dim S_1U\le\dim U\le\dim S_tU .
```
All are equal, so $`\mu(U)=0`$ is the maximum, $`B_i`$ is a maximizer and $`U=B_i`$. Then $`c_D=\dim S_tB_i=c_i`$, a contradiction.

**No element of small degree is killed by two linear forms.** Let $`f\in S_l`$ with $`0\le l\lt i`$ have a nonzero class in $`B`$. The kernel $`K`$ of $`f:W\to fW`$ is a proper subspace of $`W`$, and $`S_tK`$ is killed by $`f`$. Hence
```math
 \dim fW-\dim S_tfW\ \ge\ \lambda(W)-\lambda(K)\ \gt\ 0,
```
by the choice of $`W`$. Suppose that two independent linear forms kill the class of $`f`$, so they kill $`fW\subseteq A_{i+l}`$. The pairing of $`fW`$ with $`S_{D-l}`$ then factors through the quotient of $`S_{D-l}`$ by the multiples of these forms, which has dimension one. So $`\dim fW=1`$. As $`D-l\ge t`$ and $`S_{D-l}fW\ne0`$, also $`S_tfW\ne0`$, and the displayed difference is at most zero. This is a contradiction.

**Conclusion.** Lemma 1 applies to $`J`$ and gives $`p`$, $`s`$ and $`g`$ with (2). Put
```math
 E=\{u\in S_{i-s}:pu\in J_i\},\qquad V=\{u\in S_{i-s}:pu\in W\},\qquad b=N_{i-s}-\dim E .
```
Then $`\dim J_i=g+\dim E`$, and $`W/(W\cap pS_{i-s})`$ embeds in $`J_i/(J_i\cap pS_{i-s})`$. This gives
```math
 c_i=N_i-N_{i-s}+b-g,\qquad \dim W\le\dim V+g .
 \tag{5}
```
Let $`C`$ be the algebra of $`p^2F`$ if $`2s\le e`$ and this functional is nonzero. We claim that
```math
 \dim V\le b+N_{i-s}-N_{i-2s}.
 \tag{6}
```
Suppose first that $`C`$ is defined. Its socle degree is $`e-2s`$. The images of $`S_tV`$ and $`E`$ in $`C`$ annihilate each other, since $`F(p^2vuw)=F(v\cdot pu\cdot pw)=0`$ for $`v\in S_t`$, $`u\in E`$ and $`w\in V`$, because $`pu\in J`$ and $`pw\in W`$. The degrees of $`S_tV`$ and $`E`$ add up to $`t+2(i-s)=e-2s`$. The pairing on $`C`$ is perfect, so the image of $`S_tV`$ has dimension at most the codimension of the image of $`E`$ in $`C_{i-s}`$, and this is at most $`b`$. We have $`t=(e-2s)-2(i-s)`$ and $`i-s\lt i`$. By induction the image of $`V`$ in $`C_{i-s}`$ has dimension at most $`b`$. Therefore
```math
 \dim V\le b+N_{i-s}-\dim C_{i-s}.
```
If $`i\lt2s`$ then $`N_{i-2s}=0`$ and (6) follows. If $`i\ge2s`$ then $`C_{i-2s}=S_{i-2s}`$. Indeed $`up^2F=0`$ with $`u\in S_{i-2s}`$ means that $`up^2\in S_i`$ is zero in $`A_i=S_i`$. By induction from degree $`i-2s`$ to degree $`i-s`$ in $`C`$, where $`s\le(e-2s)-2(i-2s)=t+2s`$, we get $`\dim C_{i-s}\ge N_{i-2s}`$. This proves (6).

If $`C`$ is not defined then $`i\lt2s`$. For $`i\ge2s`$ implies $`2s\le e`$, and $`p^2F=0`$ would make $`p^2S_{i-2s}\subseteq S_i`$ zero in $`A_i`$. In this case (6) says $`\dim V\le b+N_{i-s}`$, which is trivial.

Combining (5), (6) and (2) gives
```math
 0\lt\Delta=\dim W-c_i\le 2g-\bigl(N_i-2N_{i-s}+N_{i-2s}\bigr)\le0 .
```
This contradiction proves Theorem 1. ∎

## 5. Proof of Theorem 2

Taking $`U=A_i`$ and $`t=j-i`$ in Theorem 1 gives $`h_i\le h_j`$ for $`i\le j\le e-i`$.

For the differences let $`E`$ be the free skew field over $`k`$ on three generators $`\zeta_1,\zeta_2,\zeta_3`$. We use the following consequence of [Fortin and Reutenauer, Theorem 1](https://www.mat.univie.ac.at/~slc/s/s52reut.pdf#page=4). If $`M_1,M_2,M_3`$ are matrices over $`k`$ of the same shape with source $`k^n`$ and $`\dim\sum_\nu M_\nu U\ge\dim U`$ for every subspace $`U\subseteq k^n`$, then $`\sum_\nu\zeta_\nu M_\nu`$ has column rank $`n`$ over $`E`$. Taking $`U=k^n`$ shows that there are at least $`n`$ rows. If the rank were some $`r\lt n`$, the theorem would give bases over $`k`$ in which all three matrices have a common zero block with $`n-v`$ columns and all but $`u`$ of the rows, where $`u+v=r`$. The corresponding $`n-v`$ source vectors span a space with image of dimension at most $`u\lt n-v`$, a contradiction.

Let $`A_E=A\otimes_kE`$, where $`E`$ commutes with $`A`$, and put $`\ell=\zeta_1x+\zeta_2y+\zeta_3z`$. Left multiplication by $`\ell`$ is a map of right $`E`$-spaces from degree $`l-1`$ to degree $`l`$ of $`A_E`$. By Theorem 1 with $`t=1`$ it is injective whenever $`1\le e-2(l-1)`$, that is for $`l\le m`$. The right module $`M=A_E/\ell A_E`$ therefore satisfies
```math
 \dim_EM_l=h_l-h_{l-1}\quad(1\le l\le m),\qquad \dim_EM_0=1 .
```
It is a quotient of $`E[x,y,z]`$, with central variables, by a homogeneous right ideal. Fix a graded monomial order. The leading monomials of the elements of this ideal are closed under multiplication by monomials, because the variables are central. In each degree the other monomials form a basis of the quotient over $`E`$, by the usual reduction, which divides by leading coefficients on the right. So the numbers $`\dim_EM_l`$ count the monomials of degree $`l`$ in a set closed under divisors, and by Macaulay's theorem they form an O-sequence. ∎

The theorem says nothing about the second half. There level Hilbert functions of codimension three can fall and rise again, as shown by [Zanello](https://arxiv.org/abs/math/0505678) and [Weiss](https://arxiv.org/abs/0708.3354).
