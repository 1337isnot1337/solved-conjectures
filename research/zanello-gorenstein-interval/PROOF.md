# A gap in Gorenstein Hilbert functions

OpenAI Codex and Cinna Davis, 27 December 2026

[Zanello’s Gorenstein Interval Conjecture, Conjecture 1.1(ii)](https://arxiv.org/pdf/0705.0806#page=3), asks whether two Gorenstein Hilbert functions that agree outside a symmetric pair of entries admit every intermediate value at that pair. We give a counterexample in socle degree 15 at degrees 5 and 10. In every socle degree at least 15 the number of consecutive missing values can be arbitrarily large.

The point of the construction is that an ordinary level Hilbert function can be recovered from **any** Gorenstein realization of a specified vector. A construction in just the forward direction would leave open the possibility that an unrelated Gorenstein algebra fills the gap.

## 1. A transfer theorem

Work over a field $`K`$ of characteristic zero. All algebras are standard graded and Artinian. An algebra is level of socle degree $`e`$ and type $`t`$ if its socle, the annihilator of the positive-degree ideal, is precisely its degree-$`e`$ part of dimension $`t`$. Type one is the Gorenstein case. The Hilbert function lists the dimensions of the graded pieces starting at degree zero.

Fix $`e\ge2`$, $`r\ge3`$, $`t\ge1`$ and $`d\ge2e+7`$. Write
```math
 k=r+t+1,\qquad c=d-e-3,\qquad D=d-1.
```
Let $`S`$ be the polynomial ring in the $`k`$ variables
```math
 u_1,\ldots,u_r,\quad y_1,\ldots,y_t,\quad x.
```
Define
```math
 I^0=(x^3)+x^2 y_t^{c-3}(y_1,\ldots,y_t),\qquad
 C_j=\dim(S/I^0)_j\quad(0\le j\le D).
 \tag{1}
```
Use $`C_d=0`$. To compute the numbers, put $`N_j(a)=\binom{a+j-1}{j}`$ for $`j\ge0`$ and zero for $`j\lt0`$. Then
```math
 C_j=N_j(k)-N_{j-3}(k)-N_{j-c+1}(k-1)+N_{j-c+1}(r)
 \qquad(0\le j\le D).
 \tag{2}
```
Indeed, after removing multiples of $`x^3`$, the other forbidden terms have exactly two copies of $`x`$. Removing $`x^2y_t^{c-3}`$ from these leaves the monomials without $`x`$ that contain some $`y_i`$.

Let $`v=(1,v_1,\ldots,v_{e-1},t)`$ be a vector of positive integers with $`v_1\le r`$. Define $`a`$ symmetrically by
```math
 a_{3+j}=a_{d-3-j}=v_j\quad(0\le j\le e),
 \qquad a_l=0\ \text{elsewhere}.
```
The first copy ends at $`3+e`$ and the reflected copy starts at $`c\ge4+e`$.

**Transfer theorem.** The symmetric vector
```math
 h_l=C_l+C_{d-l}+a_l\qquad(0\le l\le d)
 \tag{3}
```
is a Gorenstein Hilbert function over $`K`$ if and only if $`v`$ is a level Hilbert function over $`K`$.

**Counterexample.** Take $`d=15`$, $`e=4`$, $`t=2`$ and $`r=15`$. The [quartic pencil theorem for ordinary level functions](https://github.com/1337isnot1337/solved-conjectures/blob/4af3aba901e0a18bd0e970805d8f43f856b88535/research/zanello-level-interval/PROOF.md) gives realizations of
```math
 (1,15,16,12,2),\qquad (1,15,18,12,2)
```
and excludes $`(1,15,17,12,2)`$. Applying (3) to these three vectors gives the asserted gap. Everything except $`h_5=h_{10}`$ stays fixed.

**Unbounded gaps.** More generally fix any $`d\ge15`$ and any desired number $`m\ge1`$ of missing values. By [the quartic gap theorem](https://github.com/1337isnot1337/solved-conjectures/blob/fcac35663ae4715eae0f39381be37941df93fa5b/research/zanello-level-interval/GAPS.md) there are level vectors of socle degree four and type $`m+1`$ agreeing except at degree two and leaving $`m`$ consecutive unattainable values there. Take $`r`$ at least three and at least their common first positive entry. Applying (3) with $`e=4`$ shows that all those missing values, translated by $`C_5+C_{d-5}`$, remain impossible at degrees $`5,d-5`$. Both endpoints occur.

We prove the transfer next. The two results about quartics are used only for these applications.

## 2. The coefficient ring

We first explain why the two entries $`h_1,h_2`$ in (3) force a very particular presentation.

Use colex order on monomials in each degree, with variables increasing in the order displayed before (1). At the largest variable on which exponents differ, the smaller exponent comes first. The monomials outside $`I^0`$ are an initial segment. Indeed the exponent of $`x`$ can be zero or one without restriction. For exponent two, the exponent of $`y_t`$ must be below $`c-3`$, or equal to $`c-3`$ with no other $`y_i`$ occurring. This describes the same order in every degree. Multiplying by $`u_1`$ preserves membership and nonmembership in $`I^0`$.

Set $`b_l=C_l-C_{l-1}`$ for $`0\le l\le D`$, using $`C_{-1}=0`$. These count the allowed monomials omitting $`u_1`$. Put $`q=b_D`$ and $`M=C_D`$. The degree-$`l`$ divisors of the first $`q`$ degree-$`D`$ monomials in the remaining variables are exactly those $`b_l`$ allowed terms. Each such term can be extended by copies of $`u_2`$. The last of the $`q`$ terms is
```math
 x^2 y_t^{c-3} u_r^{D-c+1}.
```
It has more than two factors other than $`u_2`$. Removing this last term does not remove any quadratic divisor, since every allowed quadric extends using $`u_2`$. This also gives $`q\gt b_2`$. By telescoping, $`C_l=\sum_{a=0}^l b_a`$.

Now let $`A`$ realize (3) over the given characteristic-zero field. Its first two positive entries are
```math
 h_1=M+k,\qquad h_2=C_{D-1}+C_2,\qquad h_1-h_2=q-b_2.
 \tag{4}
```
By the [initial drop lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-gorenstein-interval/RIGIDITY.md), specialized from the [equality theorem for adjacent Hilbert drops](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r401-gorenstein-hilbert-projections/supporting/stanley-r401-all-adjacent-hilbert-drop-square-zero-ideal.md), there is a subspace $`W\subset A_1`$ of dimension $`M`$ such that
```math
 W^2=0,\qquad
 \dim(A/\mathop{\mathrm{Ann}}_A W)_l=C_l\quad (0\le l\le D).
 \tag{5}
```
Since $`W\subseteq(\mathop{\mathrm{Ann}}_A W)_1`$ and the dimensions agree, choose a complement to $`W`$ in $`A_1`$ and identify its symmetric algebra with $`S`$. Then $`A/\mathop{\mathrm{Ann}}_A W=S/I`$ for a homogeneous ideal $`I`$. We know the Hilbert function of $`S/I`$, without assuming $`I`$ is monomial.

For $`3\le l\lt c`$, one has $`I_l=g S_{l-3}`$ for a nonzero cubic $`g`$. Indeed $`\dim I_3=1`$, and the multiples of its generator already have the required dimensions by (2). In degree $`c`$ exactly $`t`$ further independent relations $`p_1,\ldots,p_t`$ are needed modulo $`gS_{c-3}`$. Thereafter
```math
 I_l=g S_{l-3}+\sum_{\nu=1}^t p_\nu S_{l-c}
 \qquad(c\le l\le D).
 \tag{6}
```
To see this, the colex segment of size $`C_l`$ allows exactly $`C_{l+1}`$ terms in the next degree when $`c\le l\lt D`$. A term is allowed if all its degree-$`l`$ divisors are allowed, since $`I^0`$ has no generators above $`c`$. This is Macaulay’s maximal growth bound. The quotient by the ideal generated by $`I_l`$ alone therefore has dimension at most $`C_{l+1}`$ in degree $`l+1`$. It maps onto $`S/I`$, so equality holds and $`I_{l+1}=S_1 I_l`$. This proves (6).

## 3. The remaining pairing

Identify $`A_d`$ with $`K`$ and write $`P:S_d\to K`$ for the multiplication functional restricted to products from the chosen complement. Let $`L=AW`$ and $`J=\mathop{\mathrm{Ann}}_A W`$. Since $`W^2=0`$ we have $`L\subseteq J`$. The perfect socle pairing gives
```math
 J_l=(L_{d-l})^\perp,\qquad \dim L_l=C_{d-l}.
```
Indeed a nonzero product with $`W`$ can be multiplied further to reach the socle, and that additional factor can be absorbed into $`L`$. Thus $`J/L`$ has a perfect pairing in complementary degrees. The map $`I_l\to J_l/L_l`$ is onto because all products involving $`W`$ already lie in $`L`$. It follows that
```math
 \mathop{\mathrm{rank}}\bigl(I_l\times I_{d-l}\longrightarrow K,\quad
        (s,t')\longmapsto P(st')\bigr)
 =\dim A_l-C_l-C_{d-l}.
 \tag{7}
```
This argument applies whenever (5) holds.

For $`0\le j\le e`$ the left input in (7) at $`l=3+j`$ is $`g S_j`$. On the right we have
```math
 I_{d-3-j}=I_{c+e-j}= I_c S_{e-j}
 \tag{8}
```
by (6). Thus a single space of degree-$`e`$ functionals controls all these pairings. Take
```math
 \mathcal F=\{F_p:p\in I_c\},\qquad F_p(s)=P(gps)\quad(s\in S_e).
```
Taking $`j=e`$ in (7) shows $`\dim\mathcal F=v_e=t`$, since multiplication by $`g`$ identifies $`S_e`$ with $`I_{3+e}`$. Choose a basis $`F_1,\ldots,F_t`$ of $`\mathcal F`$. At general $`j`$, an element $`gs`$ of $`g S_j`$ pairs to zero against (8) precisely when all $`F_\nu`$ vanish on $`s S_{e-j}`$. Hence
```math
 v_j=\mathop{\mathrm{rank}}\left(
 S_j\longrightarrow \bigoplus_{\nu=1}^t (S_{e-j})^\vee,\quad
 s\longmapsto \bigl(t'\mapsto F_\nu(st')\bigr)_{\nu=1}^t
 \right).
 \tag{9}
```

The kernels in (9), together with everything in degrees above $`e`$, form a homogeneous ideal. The quotient is level, since any nonzero class in degree $`j\lt e`$ has a nonzero product into degree $`e`$ by the definition of this kernel. Its Hilbert function is $`v`$. This proves necessity.

## 4. Realizing every level function

Conversely let $`v`$ be level. Since $`v_1\le r`$, it has a presentation on the $`u`$ variables, allowing unused variables. The $`t`$ coordinates of multiplication to its socle give degree-$`e`$ functionals $`F_\nu`$ on the $`u`$ variables. Extend them by zero on terms involving any other variable. Their ranks in (9) equal $`v_j`$, since every nonzero class has a nonzero product up to the socle.

Take $`I^0`$ as in (1), with $`g=x^3`$ and $`p_\nu=x^2y_t^{c-3}y_\nu`$. Define $`P`$ on the degree-$`d`$ monomial basis of $`S`$ by
```math
 P(x^5 y_t^{c-3} y_\nu m)=F_\nu(m)
 \quad\text{for every degree-}e\text{ monomial }m
 \text{ in the }u\text{ variables},
 \tag{10}
```
and put $`P=0`$ on all other monomials. The lists for different $`\nu`$ are disjoint. In particular $`P(gp_\nu s)=F_\nu(s)`$ on all of $`S_e`$. Also $`P`$ vanishes on $`g^2 S_{d-6}`$, since all terms there contain at least six copies of $`x`$. Thus the space $`\mathcal F`$ obtained from $`I^0_c`$ is exactly the span of the prescribed functionals.

For every allowed monomial $`T`$ of degree $`D`$ introduce a new variable $`z_T`$. Extend $`P`$ to a degree-$`d`$ functional $`\Phi`$ on the enlarged ring by setting $`\Phi(z_T T)=1`$ and making it zero on every other degree-$`d`$ monomial that contains a new variable. Use the Gorenstein quotient defined by $`\Phi`$, killing in each degree the kernel of multiplication against the complementary degree followed by $`\Phi`$. As in (9), these kernels define an ideal and the quotient has perfect complementary pairings.

The images of the $`z_T`$ span an $`M`$-dimensional square-zero subspace $`W`$, by pairing with the individual $`T`$. The annihilator of $`W`$ on $`S`$ in degrees through $`D`$ is exactly $`I^0`$. Indeed a monomial outside $`I^0`$ extends to an allowed $`T`$ by multiplying by a power of $`u_1`$. Pairing with this power times $`z_T`$ detects the coefficient of the original monomial alone. Every forbidden monomial pairs to zero. This also gives independence of the old degree-one generators modulo $`W`$. We have proved (5) in this construction.

Apply (7) with the annihilator just computed. In degrees below three the rank is zero. Equations (8)–(10) give the prescribed ranks $`v_j`$ in degrees $`3+j`$. If $`3+e\lt l\lt c`$, both $`I^0_l`$ and $`I^0_{d-l}`$ consist entirely of multiples of $`g`$, so their pairing has rank zero. Symmetry gives the remaining entries. This proves (3) and the theorem.
