# When level Hilbert functions must be unimodal

Claude and Cinna Davis, 27 December 2026.

A level algebra of codimension $`r`$ and type $`t`$ is a standard graded Artinian algebra $`A=\bigoplus_{l=0}^e A_l`$ over a field $`k`$ with $`\dim A_1=r`$ and $`\dim A_e=t`$ in which the elements killed by $`A_1`$ are exactly $`A_e`$. Its Hilbert function is $`h_l=\dim A_l`$. [Zanello’s Question 6](https://arxiv.org/pdf/math/0505678#page=7) asks for the largest $`t_0`$ such that every level Hilbert function of codimension three and type at most $`t_0`$ is unimodal. [Weiss, Table 1](https://arxiv.org/pdf/0708.3354#page=12) records the same problem for all $`(r,t)`$, with question marks at $`(3,2),(3,3),(3,4),(4,1),(4,2)`$.

**Theorem 1.** Over every field, a level algebra of codimension at most three and type at most four has a unimodal Hilbert function.

**Theorem 2.** Over every infinite field there are level algebras with non-unimodal Hilbert functions for

* codimension three and every type $`t\ge5`$,
* codimension four and every type $`t\ge2`$,
* codimension $`r\ge5`$ and every type.

The first example of codimension four and type two below has Hilbert function
```math
(1,4,9,16,\ldots,361,400,438,437,437,438,392,345,301,260,222,187,155,126,100,77,57,40,26,15,7,2),
```
where $`h_l=(l+1)^2`$ for $`l\le19`$.

Thus $`t_0=4`$, in every characteristic. In codimension one and two unimodality is elementary. The only pair outside the two theorems is $`(4,1)`$, the Gorenstein algebras of codimension four. They are unimodal in characteristic zero by a [preprint of Torregrosa Jiménez](https://doi.org/10.5281/zenodo.25493846) of December 2026, which we neither use nor check here. With that theorem the table is complete in characteristic zero, where the least type of a non-unimodal level algebra is five in codimension three, two in codimension four and one from codimension five on.

Type two in codimension three was [settled earlier](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/s0144-zanello-ternary-level-log-concavity/PROOF.md), with the stronger conclusion of log-concavity. In characteristic zero the cases $`r=3`$, $`t\ge5`$ and $`r=4`$, $`t\ge3`$ are due to [Weiss](https://arxiv.org/pdf/0708.3354#page=152), and $`r\ge5`$ to [Bernstein and Iarrobino](https://doi.org/10.1080/00927879208824466) and Weiss. New here are types three and four in codimension three, type two in codimension four, and the uniform treatment of all fields. For algebras defined by monomials, type two in four variables does force unimodality, by a [theorem of Boyle](https://doi.org/10.1216/RMJ-2015-45-6-1781).

## 1. Notation

Write $`P(n)=\binom{n+2}2`$ for $`n\ge0`$ and $`P(n)=0`$ for $`n<0`$. For $`0\le d\le n+1`$ we have
```math
 \Phi_d(n):=\sum_{v=0}^{d-1}(n+1-v)=d(n+1)-\binom d2=P(n)-P(n-d).            \tag{1}
```
Let $`S`$ be the polynomial ring mapping onto $`A`$ and let $`M_l`$ be the space of linear functionals on $`A_l`$. For $`g\in S_q`$ and $`f\in M_{l+q}`$ put $`(gf)(a)=f(ga)`$, which is in $`M_l`$. If $`A`$ is level of socle degree $`e`$, then
```math
 M_l=S_{e-l}M_e\qquad(0\le l\le e),                                          \tag{2}
```
since an element $`a\in A_l`$ killed by all functionals on the right satisfies $`S_{e-l}a=0`$ and hence $`a=0`$. Conversely, given a finite-dimensional space $`M_e`$ of functionals on $`S_e`$, the quotient of $`S`$ by the forms $`a\in S_l`$ with $`f(ga)=0`$ for all $`f\in M_e`$, $`g\in S_{e-l}`$ is level of type $`\dim M_e`$ and socle degree $`e`$, and its functionals are given by (2).

## 2. A fall followed by a rise

We prove Theorem 1. Extending the field changes neither the hypotheses nor the Hilbert function, so let $`k`$ be algebraically closed. Let $`S=k[x,y,z]`$ and let $`A`$ be level of type $`t`$ and socle degree $`e`$. Suppose that
```math
 h_{a-1}>h_a\quad\text{and}\quad h_{b-1}\lt h_b\qquad(a\lt b).
```
Put $`i=b-1`$ and $`m=e-i\ge1`$. We show $`t\ge5`$.

For a general linear form $`L`$ let $`\beta_l=\dim(A/LA)_l`$ and let $`\sigma_l`$ be the dimension of the kernel of $`L:A_{l-1}\to A_l`$. Then $`h_l-h_{l-1}=\beta_l-\sigma_l`$. The algebra $`A/LA`$ is a quotient of a polynomial ring in two variables, so $`\beta`$ does not increase after the first degree $`l`$ with $`\beta_l\le l`$. If $`\beta_a=a+1`$ then the relations of $`A`$ in degree $`a`$ vanish on a general line. In that case there are none and $`h_a=P(a)>P(a-1)\ge h_{a-1}`$, which is false. Therefore $`\beta_a\le a`$. With $`d=\beta_b`$ we get
```math
 \sigma_a>\beta_a\ge\beta_i\ge d>\sigma_b,\qquad 1\le d\le a\le i.             \tag{3}
```

### 2.1. Elements supported at a point

By (3) there is $`l`$ with $`a\le l\lt b`$ and $`\sigma_l>\sigma_{l+1}`$. A second general linear form $`L'`$ maps the kernel of $`L`$ on $`A_{l-1}`$ to its kernel on $`A_l`$, and this map is not injective. So with $`s=l-1\le i-1`$ there are nonzero elements of $`A_s`$ killed by both $`L`$ and $`L'`$.

Two general linear forms span the linear forms vanishing at a general point of the plane. Take the generic point $`u=(u_1,u_2,u_3)`$ with independent variables as coordinates and let $`K=k(u_1,u_2,u_3)`$. We obtain
```math
 0\ne\alpha\in A_s\otimes_kK,\qquad \lambda\alpha=0\quad\text{for all }\lambda\in Kx+Ky+Kz\text{ with }\lambda(u)=0.
```
Let $`\lambda_0=x/u_1`$, so $`\lambda_0(u)=1`$. For a form $`g`$ of degree $`q`$ the form $`g-g(u)\lambda_0^q`$ vanishes at $`u`$ and is in the ideal generated by the linear forms vanishing there. Hence
```math
 g\,\alpha=g(u)\,\lambda_0^q\,\alpha.                                          \tag{4}
```
Also $`\lambda_0^{q}\alpha\ne0`$ for $`q\le e-s`$. Indeed a nonzero element $`\lambda_0^q\alpha`$ of degree below $`e`$ is not killed by all linear forms because $`A\otimes K`$ is level. By (4) it is not killed by $`\lambda_0`$.

For $`s\le l\le e`$ define a $`k`$-linear map $`\Psi_l:M_l\to K`$ by $`\Psi_l(f)=f(\lambda_0^{l-s}\alpha)`$, with $`f`$ extended to $`A_l\otimes K`$. By (4),
```math
 \Psi_l(gf)=g(u)\,\Psi_{l+q}(f)\qquad(g\in S_q,\ f\in M_{l+q}).                \tag{5}
```
Put $`E=\Psi_e(M_e)`$. It is a finite-dimensional $`k`$-subspace of $`K`$, nonzero since $`\lambda_0^{e-s}\alpha\ne0`$. By (2) and (5) the image of $`\Psi_l`$ is
```math
 V_l=E\cdot\{g(u):g\in S_{e-l}\}.                                              \tag{6}
```
In particular $`\dim V_i\ge P(m)`$, by multiplying one nonzero member of $`E`$ by all $`g(u)`$ with $`g\in S_m`$.

### 2.2. A lower bound for the fall

We claim $`d\ge m+2`$. For every nonzero linear form $`L`$ over $`k`$ the map $`\Psi_i`$ sends $`M_i`$ onto $`V_i`$ and $`LM_{i+1}`$ onto $`L(u)V_{i+1}`$. The cokernel of $`L:M_{i+1}\to M_i`$ is dual to the kernel of $`L:A_i\to A_{i+1}`$, so for general $`L`$
```math
 \sigma_b\ge\dim V_i-\dim L(u)V_{i+1}.
```
Choose coordinates with $`L=z`$. After multiplying $`E`$ by a common denominator and dividing by a power of $`u_3`$ we may assume that $`E\subset k[u_1,u_2,u_3]`$ and that some member of $`E`$ is not divisible by $`u_3`$. Set $`u_3=0`$ in $`V_i`$. The subspace $`u_3V_{i+1}`$ goes to zero. The image of $`V_i`$ contains a nonzero polynomial times all forms of degree $`m`$ in $`u_1,u_2`$. Hence $`\sigma_b\ge m+1`$, and $`d>\sigma_b`$.

### 2.3. A lower bound for the kernel

Let $`N\subset M_i`$ be the kernel of $`\Psi_i`$. We claim
```math
 \dim N\ge\Phi_d(i).                                                           \tag{7}
```
Suppose $`f\in M_i`$ and $`Lf=0`$ for some nonzero linear form $`L`$ over $`k`$. As $`i-1\ge s`$, (5) gives $`0=\Psi_{i-1}(Lf)=L(u)\Psi_i(f)`$, and $`f\in N`$. For general $`L`$ the functionals in $`N`$ killed by $`L`$ are therefore all the functionals on $`(A/LA)_i`$. They have dimension $`\beta_i\ge d`$.

Let $`W\subset S_i`$ be the space of forms on which $`N`$ vanishes. Its codimension is $`\dim N`$. Its restriction to a general line $`L=0`$ has codimension $`\beta_i\ge d`$ in the forms of degree $`i`$ on that line. Now (7) follows from the next lemma, which is a special case of Green’s hyperplane restriction theorem.

**Lemma 3.** Let $`k`$ be infinite, let $`W\subset S_n`$ be a subspace and let $`0\le d\le n+1`$. If the restriction of $`W`$ to a general line has codimension at least $`d`$, then $`W`$ has codimension at least $`\Phi_d(n)`$.

*Proof.* Use induction on $`n`$. The case $`d=0`$ is trivial, and the case $`W=0`$ is $`P(n)\ge\Phi_d(n)`$. If $`d=n+1`$ then $`W`$ vanishes on a general line and is zero. This covers $`n=0`$. So let $`1\le d\le n`$ and $`W\ne0`$. For a general linear form $`L`$ put $`W'=\{v\in S_{n-1}:Lv\in W\}`$. The exact sequence
```math
 0\longrightarrow S_{n-1}/W'\xrightarrow{\ L\ }S_n/W\longrightarrow (S/LS)_n/(W|_{L=0})\longrightarrow0
```
shows that the codimension of $`W`$ is at least $`d`$ plus that of $`W'`$. Take a second general line, let $`Q`$ be its ring of binary forms, and let $`U\subset Q_n`$ be the restriction of $`W`$. It is nonzero, so it does not vanish at the general point where $`L=0`$ meets the line. Hence $`U+LQ_{n-1}=Q_n`$, and $`\{v\in Q_{n-1}:Lv\in U\}`$ has the same codimension as $`U`$, at least $`d`$. It contains the restriction of $`W'`$. By induction $`W'`$ has codimension at least $`\Phi_d(n-1)`$, and $`d+\Phi_d(n-1)=\Phi_d(n)`$. $`\square`$

### 2.4. The count

Since $`h_i=\dim N+\dim V_i`$,
```math
 h_i\ge\Phi_d(i)+P(m).                                                         \tag{8}
```
On the other hand $`h_i\le P(i)`$. By (1) this gives $`P(i-d)\ge P(m)`$, and therefore $`i\ge m+d`$. Also $`h_i\le tP(m)`$ by (2). Hence
```math
 (t-1)P(m)\ \ge\ \Phi_d(i)\ \ge\ \Phi_d(m+d)=\frac{d(2m+d+3)}2\ \ge\ \frac{(m+2)(3m+5)}2 .
```
Dividing by $`(m+2)/2`$ gives $`(t-1)(m+1)\ge3m+5>3(m+1)`$. So $`t\ge5`$, proving Theorem 1.

## 3. Forms on a plane curve

We turn to Theorem 2. Let $`k`$ be infinite. A general member of a finite-dimensional vector space over $`k`$ avoids any fixed proper closed subset defined over the algebraic closure, so dimension counts may be made over the algebraic closure.

For $`c\ge2`$ let $`R=k[y,z,w]/(q)`$ with $`q=y^{c-1}w-z^c`$. This polynomial is linear in $`w`$ with coprime coefficients, so it is irreducible over the algebraic closure and $`R`$ remains a domain. By (1),
```math
 H(l):=\dim R_l=P(l)-P(l-c),\qquad
 H(l)=cl+\frac{c(3-c)}2\quad(l\ge c-2).                                        \tag{9}
```

**Lemma 4.** Let $`\rho_1,\ldots,\rho_n`$ be nonzero homogeneous elements of $`R`$ and let $`l+\deg\rho_v+j_v=e`$ for each $`v`$, with $`j_v\ge0`$. If
```math
 H(l)\le\sum_vH(j_v),
```
then for general functionals $`F_1,\ldots,F_n`$ on $`R_e`$ the only $`f\in R_l`$ with $`F_v(\rho_vgf)=0`$ for all $`v`$ and all $`g\in R_{j_v}`$ is zero. Equivalently $`\sum_vR_{j_v}\rho_vF_v`$ consists of all functionals on $`R_l`$.

*Proof.* For nonzero $`f`$ the space $`\rho_vfR_{j_v}`$ has dimension $`H(j_v)`$, as $`R`$ is a domain. The condition on $`(F_1,\ldots,F_n)`$ has codimension $`\sum_vH(j_v)`$. The nonzero $`f`$ up to scalars form a family of dimension $`H(l)-1`$, which is smaller. So the tuples admitting some such $`f`$ lie in a proper closed subset. $`\square`$

The same argument in the domain $`T=k[x,y,z]`$ gives the following. A general functional $`G`$ on $`T_{2n}`$ satisfies $`gG\ne0`$ for every nonzero $`g\in T_n`$. Then also $`gG\ne0`$ for nonzero $`g`$ of any lower degree.

### 3.1. Codimension three, type at least five

This is Weiss’s family, now over any infinite field. Rename the variables so that $`R=T/(q)`$. Let $`c\ge21`$, $`e=3c`$ and $`5\le t\le H(e)+1`$. Take general functionals $`F_1,\ldots,F_{t-1}`$ on $`R_e`$ and $`G`$ on $`T_e`$, and let $`A`$ be the level algebra of the span $`M_e`$ of all of them. We compute $`h_l`$ for $`l=e-j`$ with $`c-3\le j\le c`$. Clearly
```math
 h_l\le H(l)+P(j).                                                             \tag{10}
```
Equality holds. First, $`H(2c+3)=\tfrac12(3c^2+9c)\le2(c-1)(c-2)=4P(c-3)`$ since $`c^2-21c+8\ge0`$. By Lemma 4 the $`F_v`$ generate all the functionals on $`R_{2c+3}`$. Multiplication by a nonzero linear form is injective on $`R`$, so they generate all the functionals on $`R_l`$ for each smaller $`l`$. Second, if $`g\in T_j`$ and $`gG`$ vanishes on the multiples of $`q`$, then $`g\cdot qG=0`$. The functional $`qG`$ on $`T_{2c}`$ is general because multiplication by $`q`$ is injective on $`T`$. As $`j\le c`$ we get $`g=0`$. Thus the space $`T_jG`$ has dimension $`P(j)`$ and meets the functionals on $`R_l`$ in zero.

From (9) and (10), as $`l`$ goes from $`2c`$ to $`2c+3`$ the successive differences of $`h`$ are
```math
 c-(c+1)=-1,\qquad c-c=0,\qquad c-(c-1)=1 .
```
So $`h`$ falls and then rises. For any given $`t\ge5`$ take $`c`$ large enough. The smallest choice $`c=21`$, $`t=5`$ gives socle degree $`63`$ and the entries $`946,945,945,946`$ in degrees $`42,\ldots,45`$.

### 3.2. Codimension four, type at least two

Let $`S=k[x,y,z,w]`$, $`T=k[x,y,z]=S/(w)`$ and $`R=S/(x,q)`$. Functionals on $`T_l`$ and $`R_l`$ are regarded as functionals on $`S_l`$. Let
```math
 c\ge19,\qquad e=2c+1,\qquad 2\le t\le H(e)+1 .
```
Take general functionals $`F_1,\ldots,F_{t-1},F`$ on $`R_e`$ and $`G`$ on $`T_e`$. Let $`A`$ be the level algebra of
```math
 M_e=\langle F_1,\ldots,F_{t-1},\ F+G\rangle .
```
The last generator does the work of two. The multiplier $`w`$ kills $`G`$ and leaves $`w(F+G)=wF`$, a second general functional on the curve.

Let $`l=e-j`$ with $`c-3\le j\le c`$ and let $`X_l`$ be the space of all functionals on $`R_l`$. We claim
```math
 M_l=X_l\oplus T_jG,\qquad \dim T_jG=P(j).                                     \tag{11}
```
The left side is contained in the sum because $`wG=0`$. For the sum to be direct with the stated dimension, let $`g\in T_j`$ with $`gG\in X_l`$. As $`x`$ kills $`X_l`$ we have $`g\cdot xG=0`$. The functional $`xG`$ on $`T_{2c}`$ is general and $`j\le c`$, so $`g=0`$.

It remains to see that $`X_l\subset M_l`$. Then $`M_l`$ also contains $`gG=g(F+G)-gF`$ for $`g\in T_j`$. The space $`M_l`$ contains $`S_jF_1`$ and $`S_{j-1}w(F+G)=S_{j-1}wF`$. At $`l=c+4`$, $`j=c-3`$ these generate $`X_l`$ by Lemma 4 with $`\rho_1=1`$, $`\rho_2=w`$, because
```math
 H(c+4)=\frac{c^2+11c}2\ \le\ (c-2)^2=P(c-3)+P(c-4),
```
which is $`c^2-19c+8\ge0`$. For smaller $`l`$ use again that a nonzero linear form is a nonzerodivisor on $`R`$. This proves (11).

By (9) and (11), $`h_l=H(l)+P(e-l)`$ for $`c+1\le l\le c+4`$. The successive differences are again $`-1,0,1`$. The type is $`t`$ since $`G\notin X_e`$. The codimension is four. Indeed if a linear form $`\ell=\mu x+\ell'(y,z,w)`$ kills $`M_e`$, then $`\ell'F_1=0`$ and $`\ell'=0`$ by Lemma 4 with $`l=1`$. Then $`\mu xG=0`$ and $`\mu=0`$.

For $`c=19`$ and $`t=2`$ the socle degree is $`39`$ and the four entries are $`438,437,437,438`$ in degrees $`20,\ldots,23`$. We also derive the remaining entries displayed in the introduction.

* For $`l\le19`$ the space $`M_l`$ contains $`X_l`$ and hence $`T_{39-l}G`$. The latter consists of all functionals on $`T_l`$, since $`gG\ne0`$ for nonzero $`g\in T_l`$. So $`M_l`$ consists of all functionals that vanish on $`(x,q)\cap(w)=(xw,qw)`$. In these degrees only multiples of $`xw`$ matter, and $`h_l=\binom{l+3}3-\binom{l+1}3=(l+1)^2`$.
* Let $`l=39-j\ge24`$. We show $`h_l=2P(j)+P(j-1)`$. The space $`M_l`$ consists of the functionals $`g_1F_1+(g'+wg'')(F+G)`$ with $`g_1\in R_j`$, $`g'\in T_j`$ and $`g''\in R_{j-1}`$. If this is zero then $`g'G\in X_l`$, so $`g'=0`$ as before. Then $`g_1F_1+g''wF=0`$. For a fixed nonzero pair $`(g_1,g'')`$ this imposes $`H(l)`$ independent conditions on $`(F_1,F)`$, because $`f\mapsto(g_1f,g''wf)`$ is injective on $`R_l`$. The pairs up to scalars have dimension $`P(j)+P(j-1)-1\le255`$, while $`H(l)\ge H(24)=304`$. So for general functionals no nonzero pair occurs.

### 3.3. Codimension at least five

If $`t\ge2`$, take an example of codimension four and type $`t`$ from §3.2. Add new variables $`x_5,\ldots,x_r`$ and replace $`F_1`$ by $`F_1+E_5+\cdots+E_r`$, where $`E_v`$ takes the coefficient of $`x_v^e`$. Products of a new variable with any other variable then kill $`M_e`$. For $`0\lt l\lt e`$ the new space of functionals is $`M_l`$ plus the span of the coefficients of $`x_v^l`$, which adds $`r-4`$ to $`h_l`$. The type is unchanged.

If $`t=1`$, use the construction of Bernstein and Iarrobino. Let $`F_1,F_2`$ be general functionals on $`k[x,y,z]_{15}`$ and let $`B`$ be their level algebra. For a nonzero $`g`$ of degree nine the condition $`gF_1=gF_2=0`$ has codimension $`2P(6)=56`$, and such $`g`$ form a family of dimension $`P(9)-1=54`$. So no such $`g`$ exists and $`B`$ has no relations of degree at most nine. The functional
```math
 u_1^av_1^bg\ \longmapsto\ \begin{cases}F_1(g)&(a,b)=(1,0)\\F_2(g)&(a,b)=(0,1)\\0&\text{otherwise}\end{cases}
```
on forms of degree $`16`$ in $`x,y,z,u_1,v_1`$ defines a Gorenstein algebra. In degree $`l`$ its part free of $`u_1,v_1`$ is $`B_l`$, and its part linear in $`u_1,v_1`$ is dual to $`B_{16-l}`$. So its Hilbert function has the entries
```math
 P(7)+P(9)=91,\qquad 2P(8)=90,\qquad P(9)+P(7)=91
```
in degrees $`7,8,9`$. This is codimension five. For larger codimension add powers of new variables to the functional as before. This proves Theorem 2.
