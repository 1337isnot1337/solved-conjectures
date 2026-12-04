# Unimodality of $`(1+q^n)`$ times a Gaussian binomial coefficient: a proof of the Jin–Nebel conjecture

Yassine Smara, December 4, 2026. This is a Markdown transcription of the published paper ([DOI 10.5281/zenodo.24805344](https://doi.org/10.5281/zenodo.24805344)). Numbering follows the paper: Conjecture 1.1, Theorems 1.2 and 1.3, Lemmas, Propositions, Question and Remark share one counter per section, and equations are numbered (1) to (8). Citations in square brackets refer to the list of references at the end. Notation: $`{m \brack k}_q`$ is the Gaussian binomial coefficient and $`[j]_q=1+q+\dots+q^{j-1}`$.

## Abstract

Let $`{m \brack k}_q`$ be the Gaussian binomial coefficient and $`[j]_q=1+q+\dots+q^{j-1}`$. In 2015 E. Y. Jin and M. E. Nebel conjectured that, for $`m\ge n\ge1`$, the polynomial $`(1+q^n){m \brack n-1}_q`$ is unimodal when $`n`$ is odd, and that $`(1+q^n)[j]_q{m \brack n-1}_q`$ is unimodal for every even $`j\ge2`$ when $`n`$ is even. We prove this conjecture. Writing $`{m \brack n-1}_q`$ as the generating function $`G(a,b)`$ of partitions in an $`a\times b`$ box, the conjecture reduces to the unimodality of $`(1+q^d)(1+q)^\sigma G(a,b)`$ for $`d\in\{a+1,b+1\}`$, where $`\sigma\in\{0,1\}`$ is determined by parities. In terms of the decomposition of $`G(a,b)`$ into centred intervals, this amounts to comparing the multiplicities of short intervals with those of reflected longer ones. Small heights $`b\le4`$ are treated with explicit quasi-polynomial formulas; heights $`5\le b\le10`$ by a quasi-polynomial approximation of the coefficients and the concavity of a B-spline near its centre; heights $`b\ge11`$ by Fourier inversion, using the product formula for the characteristic function of a random $`b`$-subset and Gaussian and saddle-point type bounds. The remaining finite range ($`4\le b\le35`$, $`a`$ below explicit thresholds) is checked by an exact computation. The whole proof, including the finite computations, has been formalised in the Lean 4 proof assistant, where the computations are checked by the kernel.

Mathematics Subject Classification (2020): primary 05A20; secondary 05A17, 05A30, 42A38, 68V20. Keywords: unimodality, Gaussian binomial coefficients, $`q`$-binomial coefficients, centred intervals, B-splines, characteristic functions, Lean 4.

## 1. Introduction

For integers $`m\ge k\ge0`$ let
```math
{m \brack k}_q=\prod_{i=1}^{k}\frac{1-q^{m-k+i}}{1-q^i}
```
be the Gaussian binomial coefficient, a polynomial in $`q`$ of degree $`k(m-k)`$ with nonnegative integer coefficients, and let $`{[j]_q}=1+q+\dots+q^{j-1}`$. A polynomial $`\sum_kp_kq^k`$ with nonnegative coefficients is *unimodal* if there is an index $`c`$ such that $`p_0\le p_1\le\dots\le p_c`$ and $`p_c\ge p_{c+1}\ge\cdots`$. The unimodality of $`{m \brack k}_q`$ is a classical theorem of Sylvester [Sylvester]; see [Stanley, Proctor] for linear-algebraic proofs and [OHara] for a constructive one.

In their study of $`q`$-analogues of Koshy’s formula for Catalan numbers, E. Y. Jin and M. E. Nebel [JN] considered the terms $`T_r(n,q)`$ of a $`q`$-analogue due to Andrews [Andrews]. Among the questions of Andrews recalled in the introduction of [JN] are whether $`T_r(n,q)`$ is a polynomial in $`q`$ (question (1) there) and whether it has nonnegative coefficients for $`n\ge2r`$ (question (2)). Jin and Nebel proved that $`T_r(n,q)`$ is a polynomial, that it has nonnegative coefficients when $`n`$ is even, and that $`(1+q)T_r(n,q)`$ has nonnegative coefficients when $`n`$ is odd [JN, Theorem 4.1]. In the last section of [JN] (Section 7, “Conjecture”; the statement also appears in the abstract and at the end of the introduction of [JN]) they proposed the following conjecture.

**Conjecture 1.1 (Jin–Nebel [JN, §7]).** Let $`m\ge n\ge1`$.

1.  If $`n`$ is odd, the polynomial $`(1+q^n){m \brack n-1}_q`$ is unimodal.

2.  If $`n`$ is even, the polynomial $`(1+q^n){[j]_q}{m \brack n-1}_q`$ is unimodal for every even $`j\ge2`$.

(The source says “for any even $`j\ne0`$”; with $`{[j]_q}=1+q+\dots+q^{j-1}`$ as in [JN], this means even $`j\ge2`$. The definition of unimodality above is that of [JN, §4].) According to [JN, §7], the conjecture, combined with the identity (6.3) of [JN], implies that $`T_r(n,q)`$ has nonnegative coefficients for odd $`n\ge2r+1`$, which according to the introduction of [JN] would answer question (2) for odd $`n`$, and that the polynomials $`T_r^{(j)}(n,q)`$ of [JN, §6] have nonnegative coefficients for $`n\ge2r-j+1`$. We only report these statements of [JN]: the deduction is not reproduced, verified or used in the present paper, and we do not claim it as a result. The factor $`{[j]_q}`$ cannot be omitted in (b): $`(1+q^4){5 \brack 3}_q`$ is not unimodal (its coefficients in degrees $`4,5,6`$ are $`3,2,3`$).

### Previous work

The difficulty is that unimodality of $`{m \brack n-1}_q`$ alone does not suffice. In the language of Section 2, the product by $`1+q^n`$ creates negative contributions from short centred intervals, and one has to compare their multiplicities with those of reflected longer intervals. For odd $`n`$ this reformulation was written down in a research note of the collection *Solved conjectures in combinatorics and number theory* [SC]: if $`{m \brack n-1}_q=\sum_sc_sq^{(D-s+1)/2}{[s]_q}`$, with $`D=(n-1)(m-n+1)`$, is the decomposition into centred intervals, then (a) is equivalent to $`c_{n+t}\ge c_{n-t}`$ for $`t=2,4,\dots,n-1`$. That note proves no case of these inequalities, reports a finite search without counterexample ($`m\le100`$, $`n\le60`$), and explains why the usual unimodality theorem and some related results (Reiner–Stanton’s centred Gaussian differences, as used by Ji for $`q`$-Kaplansky numbers) do not give them; the corresponding issue (#82) of that repository was open at the time of writing. Our Lemma 2.5 is the same reformulation, extended to even $`n`$ and to arbitrary shifts.

The strict unimodality of $`{m \brack k}_q`$ and lower bounds for the differences of consecutive coefficients were proved by Pak and Panova [PP1, PP2], Dhand [Dhand] and Zanello [Zanello]. These results do not imply the conjecture: in the critical range, the conjecture requires that a difference of consecutive coefficients far from the centre dominates a difference closer to the centre, which is an upper bound on the latter in terms of the former.

We searched the literature for a proof or a disproof of Conjecture 1.1 (December 4, 2026): the three works citing [JN] that are listed by OpenAlex, Semantic Scholar and zbMATH (by Zhou and Chu, by Chen and Chu, and by Cigler) concern identities and determinants related to Catalan numbers and, as far as we could ascertain, do not deal with unimodality; searches on arXiv and in public code repositories found no further work on the conjecture. We are not aware of any earlier proof, or claim of a proof, of any infinite family of cases of Conjecture 1.1.

### Results

For integers $`a,b\ge0`$ put
```math
G(a,b)={a+b \brack b}_q=\sum_{k=0}^{ab}G_k(a,b)\,q^k ,
```
the generating function of partitions whose Young diagram fits in a box with $`b`$ rows and $`a`$ columns. For integers $`a\ge b\ge1`$ and $`d\ge1`$ let
```math
\sigma=\sigma(a,b,d)=\begin{cases}1&\text{if }ab\text{ and }d\text{ are both even},\\0&\text{otherwise,}\end{cases}\qquad
P_{a,b,d}=(1+q^d)(1+q)^{\sigma}G(a,b).
```

**Theorem 1.2.** Conjecture 1.1 holds.

Theorem 1.2 follows (Proposition 2.4) from the following statement about rectangles.

**Theorem 1.3.** For all integers $`a\ge b\ge1`$, the polynomial $`P_{a,b,d}`$ is unimodal for $`d=b+1`$ and for $`d=a+1`$:
```math
\tag{1}
(1+q^d)(1+q)^{\sigma(a,b,d)}\,G(a,b)\ \text{ is unimodal}\qquad(a\ge b\ge1,\ d\in\{a+1,b+1\}).
```

Propositions 3.1, 4.3 and 5.1 below prove (1) for every $`1\le d\le a+1`$ in their ranges of $`(a,b)`$; only in the finite range of Section 6 do we restrict ourselves to the two shifts $`d\in\{b+1,a+1\}`$, which are the ones needed for Theorem 1.2.

### Outline of the proof

In Section 2 we recall the decomposition of a palindromic unimodal polynomial into centred intervals, prove Sylvester’s theorem by the $`\mathfrak{sl}_2`$ method, reduce Theorem 1.2 to Theorem 1.3, and translate (1) into inequalities between multiplicities of centred intervals (criterion (2)). Heights $`b\le4`$ are treated in Section 3 by explicit formulas. For $`5\le b\le10`$ (Section 4), the coefficients of $`(1-q)^2G(a,b)`$ are expanded through a quasi-polynomial kernel, which is compared with its polynomial approximation (bound (3)); the main term is a sum of two second derivatives of a B-spline, which is negative in the relevant range, so that $`(1+q^d)G(a,b)`$ is concave on the band where unimodality could fail. For $`b\ge11`$ (Section 5), the differences of consecutive coefficients are written as Fourier integrals (formula (4)), and the integral is shown to be positive by splitting it into a positive arc near $`0`$ and tails controlled by Gaussian bounds and a saddle-point type bound for a random $`b`$-subset. These analytic regimes require $`a`$ to exceed explicit thresholds when $`b\le35`$; the remaining finite range is checked by an exact computation, described in Section 6. Section 7 describes the computer verification and the formalisation in Lean 4, and Section 8 contains some remarks.

## 2. Preliminaries and reduction

### Centred intervals

For a polynomial $`Q=\sum_kQ_kq^k`$ we put $`Q_k=0`$ for $`k<0`$ and for $`k>\deg Q`$. Let $`D'\ge0`$ be an integer. We say that $`Q`$ is *palindromic* of degree $`D'`$ if $`Q_k=Q_{D'-k}`$ for all $`k`$ (equivalently, $`q^{D'}Q(1/q)=Q(q)`$). For an integer $`s`$ with $`1\le s\le D'+1`$ and $`s\equiv D'+1\pmod 2`$ put $`k_s=(D'+1-s)/2`$; the polynomial $`q^{k_s}{[s]_q}`$ is palindromic of degree $`D'`$, and we call it the *centred interval* of length $`s`$ (with respect to $`D'`$). For such $`s`$ put
```math
f_s(Q)=Q_{k_s}-Q_{k_s-1},
```
and put $`f_s(Q)=0`$ for every other integer $`s\ge1`$. When $`Q`$ is clear from the context we write $`f_s`$.

**Lemma 2.1.** Let $`Q`$ be palindromic of degree $`D'`$. Then $`Q=\sum_{s\ge1}f_s(Q)\,q^{k_s}{[s]_q}`$, and this is the only way of writing $`Q`$ as a linear combination of the centred intervals of degree $`D'`$. The polynomial $`Q`$ has nonnegative coefficients and is unimodal if and only if $`f_s(Q)\ge0`$ for all $`s`$, that is, if and only if $`Q_0\le Q_1\le\dots\le Q_{\lfloor D'/2\rfloor}`$ and $`Q_0\ge0`$.

*Proof.* For $`0\le k\le D'/2`$ the coefficient of $`q^k`$ in the sum is $`\sum_{s\,:\,k_s\le k}f_s=\sum_{j=0}^{k}(Q_j-Q_{j-1})=Q_k`$, and both sides are palindromic of degree $`D'`$. Uniqueness holds because the centred intervals have distinct lowest degrees $`k_s`$. If the coefficients increase weakly up to the middle and $`Q_0\ge0`$, then by symmetry $`Q`$ is unimodal with nonnegative coefficients. Conversely, let $`Q`$ have nonnegative coefficients and be unimodal, with the coefficients increasing weakly up to an index $`c`$ and decreasing weakly from $`c`$ on. If $`c\ge D'/2`$ there is nothing to prove. If $`c<D'/2`$, then $`Q_c=Q_{D'-c}`$ and the coefficients are nonincreasing on $`[c,D'-c]`$, so they are constant there; hence they increase weakly up to $`\lfloor D'/2\rfloor`$.

$`\square`$

We shall use repeatedly that the centred intervals of a fixed degree are stable under sums, so that a sum of palindromic unimodal polynomials with nonnegative coefficients and the same degree $`D'`$ is palindromic and unimodal, and the following classical fact [Stanley, Proposition 1].

**Lemma 2.2.** If $`Q`$ and $`R`$ are palindromic of degrees $`D_1`$ and $`D_2`$, unimodal, with nonnegative coefficients, then $`QR`$ is palindromic of degree $`D_1+D_2`$, unimodal, with nonnegative coefficients.

*Proof.* By Lemma 2.1 and bilinearity it suffices to treat $`Q={[s]_q}`$ and $`R={[t]_q}`$ (up to monomial factors, which shift both the degree and the centre consistently). Then $`{[s]_q}{[t]_q}=\sum_{i=0}^{\min(s,t)-1}q^i{[s+t-1-2i]_q}`$ is a nonnegative combination of centred intervals of degree $`s+t-2`$.

$`\square`$

**Lemma 2.3 (Sylvester).** For $`a,b\ge0`$ the polynomial $`G(a,b)`$ is palindromic of degree $`ab`$ and unimodal.

*Proof.* Palindromicity follows from the bijection that rotates a partition in the $`b\times a`$ box by $`180^\circ`$ and takes its complement. For unimodality we give the $`\mathfrak{sl}_2`$ argument (compare [Proctor, Stanley]). Let $`N=a+b`$ and let $`e_0,\dots,e_{N-1}`$ be an orthonormal basis of $`\mathbb{C}^N`$. Let $`E`$ be the operator with $`Ee_i=\sqrt{(i+1)(N-1-i)}\,e_{i+1}`$ for $`i<N-1`$ and $`Ee_{N-1}=0`$, and let $`F=E^*`$. Then $`[E,F]e_i=(2i-(N-1))e_i`$. Let $`E,F`$ act on $`\bigwedge^b\mathbb{C}^N`$ as derivations, i.e. by the sum of their actions on the factors; the extended operators are still adjoint to each other for the induced inner product, and their commutator $`H`$ is the derivation extending $`[E,F]`$, which is diagonal in the basis $`e_{i_1}\wedge\dots\wedge e_{i_b}`$ ($`i_1<\dots<i_b`$) with eigenvalue $`2\sum_\nu i_\nu-b(N-1)=2k-ab`$, where $`k=\sum_\nu i_\nu-b(b-1)/2`$. The map $`\{i_1<\dots<i_b\}\mapsto(i_b-b+1,\dots,i_2-1,i_1)`$ is a bijection onto the partitions in the $`b\times a`$ box, with $`k`$ equal to the size, so the eigenspace $`V_w`$ of $`H`$ for the eigenvalue $`w=2k-ab`$ has dimension $`G_k(a,b)`$. Since $`[H,E]=2E`$, $`E`$ maps $`V_w`$ into $`V_{w+2}`$. For $`v\in V_w`$, $`\|Ev\|^2=\langle FEv,v\rangle=\langle (EF-H)v,v\rangle=\|Fv\|^2-w\|v\|^2`$. Hence $`E\colon V_w\to V_{w+2}`$ is injective for $`w<0`$, that is, $`G_k(a,b)\le G_{k+1}(a,b)`$ whenever $`2k-ab<0`$; with Lemma 2.1 this is unimodality.

$`\square`$

### Reduction to rectangles

**Proposition 2.4.** Theorem 1.3 implies Theorem 1.2.

*Proof.* Let $`m\ge n\ge1`$. If $`n=1`$, then $`n`$ is odd and $`(1+q){m \brack 0}_q=1+q`$ is unimodal. Let $`n\ge2`$, and let $`a\ge b`$ be the two numbers $`n-1`$ and $`m-n+1`$ in decreasing order; both are $`\ge1`$, and $`{m \brack n-1}_q=G(a,b)`$ by the symmetry $`{a+b \brack a}_q={a+b \brack b}_q`$. Put $`d=n`$: if $`n-1=b`$ then $`d=b+1`$, and if $`n-1=a`$ then $`d=a+1`$, so Theorem 1.3 applies to $`(a,b,d)`$. Put $`D=ab=(n-1)(m-n+1)`$.

If $`n`$ is odd, then $`\sigma=0`$ and $`P_{a,b,d}=(1+q^n){m \brack n-1}_q`$, which proves (a).

Let $`n`$ be even and $`j\ge2`$ even. If $`D`$ is odd, then $`\sigma=0`$, so $`(1+q^n){m \brack n-1}_q`$ is unimodal; it is palindromic (of degree $`D+n`$) with nonnegative coefficients, and so is $`{[j]_q}`$; Lemma 2.2 gives (b). If $`D`$ is even, then $`\sigma=1`$, so $`R=(1+q)(1+q^n){m \brack n-1}_q`$ is palindromic of the odd degree $`D'=D+n+1`$ and unimodal. By Lemma 2.1 it is a nonnegative combination of centred intervals $`q^{(D'+1-2r)/2}{[2r]_q}`$ of even lengths. Write $`j=2h`$; then $`{[j]_q}=(1+q)\,[h]_{q^2}`$ and $`(1+q^n){[j]_q}{m \brack n-1}_q=R\cdot[h]_{q^2}`$. For each $`r\ge1`$,
```math
{[2r]_q}\,[h]_{q^2}=(1+q)\,[r]_{q^2}[h]_{q^2}=(1+q)\,S(q^2),\qquad S={[r]_q}{[h]_q},
```
and since $`S`$ is palindromic and unimodal with nonnegative coefficients (Lemma 2.2), the coefficients of $`(1+q)S(q^2)`$ are those of $`S`$, each repeated twice; this polynomial is therefore palindromic of degree $`2r-1+2(h-1)`$ and unimodal. Multiplied by $`q^{(D'+1-2r)/2}`$, all these polynomials are palindromic of the same degree $`D'+2h-2`$, so their nonnegative combination $`R\cdot[h]_{q^2}`$ is unimodal. This proves (b).

$`\square`$

### The criterion

**Lemma 2.5.** Let $`Q`$ be palindromic of degree $`D'`$, unimodal, with nonnegative coefficients, and let $`d\ge1`$. Then $`(1+q^d)Q`$ is palindromic of degree $`D'+d`$ with nonnegative coefficients, and it is unimodal if and only if
```math
\tag{2}
f_s(Q)\le f_{2d-s}(Q)\qquad\text{for } 1\le s\lt d .
```

*Proof.* With $`{[0]_q}=0`$ one checks directly the identities
```math
(1+q^d){[s]_q}=\begin{cases}{[s+d]_q}+q^d{[s-d]_q},&s\ge d,\\ {[s+d]_q}-q^s{[d-s]_q},&s\lt d.\end{cases}
```
If $`q^{k}{[s]_q}`$ is a centred interval of degree $`D'`$, all the polynomials $`q^k{[s+d]_q}`$, $`q^{k+d}{[s-d]_q}`$ and $`q^{k+s}{[d-s]_q}`$ are centred intervals of degree $`D'+d`$. By Lemma 2.1 applied to $`Q`$, the multiplicity of the centred interval of length $`L`$ in $`(1+q^d)Q`$ is therefore $`f_{L-d}+f_{L+d}`$ for $`L>d`$, $`f_{2d}`$ for $`L=d`$, and $`f_{L+d}-f_{d-L}`$ for $`1\le L<d`$. The first two are nonnegative, and with $`s=d-L`$ the last one is $`f_{2d-s}-f_s`$. Lemma 2.1, applied to $`(1+q^d)Q`$, concludes.

$`\square`$

In (2) the lengths $`s`$ and $`2d-s`$ have the same parity, and $`f_t=0`$ for $`t>D'+1`$. In our applications $`Q=(1+q)^\sigma G(a,b)`$ with $`D'=ab+\sigma`$, $`b\ge2`$ and $`d\le a+1`$, so $`2d-s\le2a+1\le D'+1`$.

The following observation will be used in the analytic regimes and in the finite computation.

**Lemma 2.6.** Let $`Q`$ be palindromic of degree $`D'`$, unimodal, with nonnegative coefficients, $`d\ge1`$ and $`P=(1+q^d)Q`$. Then $`P_k\ge P_{k-1}`$ for all $`k\le\lfloor D'/2\rfloor`$, and $`P`$ is unimodal if and only if $`P_k\ge P_{k-1}`$ for all $`k`$ in the band $`\lfloor D'/2\rfloor<k\le\lfloor(D'+d)/2\rfloor`$.

*Proof.* $`P_k-P_{k-1}=(Q_k-Q_{k-1})+(Q_{k-d}-Q_{k-d-1})`$, and both terms are nonnegative when $`k\le D'/2`$ by Lemma 2.1. The second statement follows from Lemma 2.1 applied to $`P`$, which is palindromic of degree $`D'+d`$.

$`\square`$

## 3. Heights at most four

In this section $`Q=(1+q)^\sigma G(a,b)`$, $`D'=ab+\sigma`$, and $`f_s=f_s(Q)`$. By Lemmas 2.3, 2.2 and 2.5, property (1) for a given $`d`$ is equivalent to (2). For $`1\le s<d`$ we write $`t=2d-s`$; when $`f_s\ne0`$, $`s\equiv D'+1\pmod2`$, and then
```math
k_s-k_t=d-s>0,\qquad k_s+k_t=D'+1-d\ge D'-a .
```
For $`b\ge2`$, $`k_t\ge0`$ (see the remark after Lemma 2.5) and $`k_s\le\lfloor D'/2\rfloor`$, so $`f_s=H(k_s)`$ and $`f_t=H(k_t)`$, where $`H(k)`$ denotes the coefficient of $`q^k`$ in $`(1-q)Q`$ (this holds for $`0\le k\le\lfloor D'/2\rfloor`$).

**Proposition 3.1.** Property (1) holds for $`b\in\{1,2,3\}`$, all $`a\ge b`$ and all $`1\le d\le a+1`$, and for $`b=4`$, all $`a\ge134`$ and all $`1\le d\le a+1`$.

*Proof.* *Height $`1`$.* Here $`G(a,1)={[a+1]_q}`$, and since $`d\le a+1`$, $`(1+q^d){[a+1]_q}={[a+1+d]_q}+q^d{[a+1-d]_q}`$ is a nonnegative combination of centred intervals; the factor $`(1+q)^\sigma`$ preserves unimodality by Lemma 2.2.

*Height $`2`$.* Since $`(1-q)G(a,2)=(1-q^{a+1})(1-q^{a+2})/(1-q^2)`$, the coefficient of $`q^k`$ in $`(1-q)G(a,2)`$ is $`1`$ for even $`k\le a`$ and $`0`$ for odd $`k\le a`$. As $`D=2a`$, the centred intervals of $`G(a,2)`$ are those of lengths $`2a+1,2a-3,2a-7,\dots`$ (down to $`1`$ or $`3`$), each with multiplicity $`1`$. If $`d`$ is odd, then $`\sigma=0`$, and if $`f_s=1`$ then $`s\equiv2a+1\pmod4`$ and $`t=2d-s\equiv2-s\equiv s\pmod4`$ (as $`s`$ is odd), with $`s<t\le2a+1`$; hence $`f_t=1`$. If $`d`$ is even, then $`\sigma=1`$; since $`(1+q){[r]_q}={[r+1]_q}+q{[r-1]_q}`$, the centred intervals of $`Q=(1+q)G(a,2)`$ are those of all even lengths $`2,4,\dots,2a+2`$, each with multiplicity $`1`$; if $`f_s=1`$ then $`s`$ is even and $`t=2d-s`$ is even with $`s<t\le2a`$, so $`f_t=1`$. In both cases (2) holds.

*Height $`3`$.* Let $`p(k)`$ be the number of solutions of $`2x+3y=k`$ and $`\pi(k)`$ that of $`x+3y=k`$ in nonnegative integers ($`p(k)=\pi(k)=0`$ for $`k<0`$); for $`k\ge0`$,
```math
p(k)=\lfloor k/6\rfloor+1-\mathbf{1}_{k\equiv1\ (6)},\qquad \pi(k)=\lfloor k/3\rfloor+1 .
```
We have $`(1-q)G(a,3)=\prod_{i=1}^3(1-q^{a+i})/((1-q^2)(1-q^3))`$, and the products of two or more factors $`q^{a+i}`$ have degree at least $`2a+3>\lfloor(3a+1)/2\rfloor`$. Since $`q(1+q+q^2)/((1-q^2)(1-q^3))=q/((1-q)(1-q^2))`$ and $`q(1+q+q^2)/((1-q)(1-q^3))=q/(1-q)^2`$, we obtain, for $`0\le k\le\lfloor D'/2\rfloor`$,
```math
H(k)=p(k)-\max\bigl(0,\lfloor(k-a+1)/2\rfloor\bigr)\ \ (\sigma=0),\qquad
H(k)=\pi(k)-\max(0,k-a)\ \ (\sigma=1).
```
Write $`k_s=a+i`$ and $`k_t=a+j`$; then $`i-j=d-s>0`$ and $`i+j=a+\sigma+1-d\ge\sigma`$. We must show $`H(a+i)\le H(a+j)`$.

Let $`\sigma=0`$; then $`i\ge1`$. Suppose first $`j\ge-1`$, so that all ranks between $`k_t`$ and $`k_s`$ are $`\ge a-1`$. If $`a`$ is even, then $`D=3a`$ is even, so $`d`$ is odd (as $`\sigma=0`$) and $`s\equiv D'+1`$ is odd; hence $`i-j`$ is even. For every $`k`$, $`p(k+2)-p(k)\in\{0,1\}`$ (removing one $`2`$ is a bijection from the solutions for $`k+2`$ with $`x\ge1`$ onto those for $`k`$, and there is at most one solution with $`x=0`$), while for $`k\ge a-1`$ the correction $`\max(0,\lfloor(k-a+1)/2\rfloor)`$ increases by exactly $`1`$ from $`k`$ to $`k+2`$. Hence $`H(k+2)\le H(k)`$ for $`k\ge a-1`$, and $`H(a+i)\le H(a+j)`$. If $`a`$ is odd, then for every $`k\ge0`$ the difference $`p(k+1)-p(k)`$ is positive only for $`k\equiv1,5\pmod 6`$, where it equals $`1`$ (inspect $`k\bmod6`$), and for odd $`k\ge a-1`$ the correction increases by exactly $`1`$ from $`k`$ to $`k+1`$. Hence $`H(k+1)\le H(k)`$ for $`k\ge a-1`$, and again $`H(a+i)\le H(a+j)`$. Suppose now $`j\le-2`$; then $`i\ge-j\ge2`$, the correction vanishes at $`a+j`$ and equals $`\lfloor(i+1)/2\rfloor\ge i/2`$ at $`a+i`$. Since $`-1/6\le p(k)-k/6\le1`$ for $`k\ge0`$,
```math
H(a+i)-H(a+j)\le\frac{i-j}{6}+\frac76-\frac i2\le\frac{2i+7}{6}-\frac i2=\frac{7-i}{6}\le\frac56 .
```
As $`H(a+i)-H(a+j)`$ is an integer, it is $`\le0`$.

Let $`\sigma=1`$. For $`k\ge a`$, $`H(k+1)-H(k)=\pi(k+1)-\pi(k)-1\le0`$, which settles the case $`j\ge0`$. If $`j<0`$, then $`i\ge1-j\ge2`$ and $`H(a+i)-H(a+j)\le\frac{i-j}{3}+\frac23-i\le\frac{2i-1}{3}+\frac23-i=\frac{1-i}3<0`$.

*Height $`4`$, $`a\ge134`$.* Here $`D=4a`$ is even, so $`\sigma=1`$ if and only if $`d`$ is even. Put $`h=2`$ if $`\sigma=0`$ and $`h=1`$ if $`\sigma=1`$. In both cases $`d\equiv s\pmod2`$ for every $`s`$ with $`f_s\ne0`$, so $`k_s-k_t=d-s`$ is a positive multiple of $`h`$. Moreover $`(1-q^h)(1-q)(1+q)^\sigma=(1-q)(1-q^2)`$, hence
```math
H(k)-H(k-h)=[q^k]\frac{\prod_{i=1}^4(1-q^{a+i})}{(1-q^3)(1-q^4)}=A(k)-\sum_{i=1}^{4}A(k-a-i)\qquad(0\le k\le2a),
```
where $`A(k)`$ is the number of solutions of $`3x+4y=k`$ in nonnegative integers ($`A(k)=0`$ for $`k<0`$), the products of two factors $`q^{a+i}`$ having degree $`\ge2a+3`$. For $`k\ge0`$ we have $`A(k+12)=A(k)+1`$: the solutions for $`k+12`$ with $`y\ge3`$ correspond to the solutions for $`k`$, and there is exactly one solution with $`y\in\{0,1,2\}`$, namely the one with $`y\equiv k\pmod3`$. Since $`0\le A(k)\le1`$ for $`0\le k<12`$, we get $`k/12-1\le A(k)\le k/12+1`$ for $`k\ge0`$, and the lower bound also holds for $`k<0`$. Hence $`H(k)-H(k-h)\le(4a-3k+70)/12`$ for $`0\le k\le2a`$. Now $`H(k_s)-H(k_t)`$ is the sum of $`H(k)-H(k-h)`$ over the arithmetic progression $`k=k_t+h,k_t+2h,\dots,k_s`$, which lies in $`[0,2a]`$, and whose mean is
```math
\frac{k_s+k_t+h}{2}=\frac{4a+\sigma+1-d+h}{2}\ge\frac{3a+2}{2}.
```
Hence $`H(k_s)-H(k_t)`$ is at most the number of terms times $`(4a+70-3(3a+2)/2)/12=(134-a)/24\le0`$.

$`\square`$

## 4. Heights from five to ten

In this section $`5\le b\le10`$ and we prove that $`(1+q^d)G(a,b)`$ is unimodal for all $`1\le d\le a+1`$ when $`a`$ is at least the threshold $`a_b`$ of Table 1; by Lemma 2.2 this gives (1) for these $`(a,b)`$. We put
```math
p=b-3,\qquad B=\frac{b(b+1)}2,\qquad H=2a+b+1,\qquad \ell=\mathop{\mathrm{lcm}}(1,2,\dots,b),
```
and $`x_+=\max(x,0)`$; we write $`x_+^j`$ for $`(x_+)^j`$, with $`x_+^0=1`$. The letters $`p`$ and $`H`$ no longer have the meaning they had in Section 3.

### The kernel

Define integers $`E(k)`$, $`k\in\mathbb{Z}`$, by
```math
\sum_{k\ge0}E(k)q^k=\frac{(1-q)^2}{\prod_{i=1}^b(1-q^i)},\qquad E(k)=0\ (k<0).
```
Expanding the numerator of $`(1-q)^2G(a,b)=\prod_{i=1}^b(1-q^{a+i})\cdot(1-q)^2/\prod_{i=1}^{b}(1-q^i)`$, we get for every $`v\in\mathbb{Z}`$
```math
[q^v](1-q)^2G(a,b)=\sum_{J\subseteq\{1,\dots,b\}}(-1)^{|J|}\,E\Bigl(v-\sum_{i\in J}(a+i)\Bigr).
```

**Lemma 4.1.** For every $`\rho\in\{0,\dots,\ell-1\}`$ there is a polynomial $`\Pi_\rho`$ of degree at most $`p`$ such that $`E(k)=\Pi_\rho(k)`$ for all $`k\ge0`$ with $`k\equiv\rho\pmod\ell`$. Put $`X=X(k)=2k+B-2`$ and $`c_b=2^p\,b!\,p!`$, and write $`c_b\Pi_\rho(k)-X^p=\sum_{j\le p}\alpha_{\rho,j}X^j`$. Then $`\alpha_{\rho,p}=0`$ for all $`\rho`$, and with the numbers $`e_j`$ of Table 1,
```math
\tag{3}
\bigl|c_b\,E(k)-X_+^p\bigr|\le\sum_{j=0}^{p-1}e_j\,X_+^j\qquad\text{for all }k\in\mathbb{Z} .
```

*Proof.* The series $`(1-q^\ell)^{p+1}\sum_kE(k)q^k=(1-q)^2(1-q^\ell)^{b-2}/\prod_{i=1}^b(1-q^i)`$ is a polynomial: a primitive $`m`$-th root of unity ($`m\le b`$, so $`m\mid\ell`$) is a root of the denominator of multiplicity $`\lfloor b/m\rfloor`$, and of the numerator of multiplicity $`b`$ if $`m=1`$ and $`b-2\ge\lfloor b/m\rfloor`$ if $`m\ge2`$. Its degree is $`(p+1)\ell+2-B<(p+1)\ell`$. Hence $`\sum_{t=0}^{p+1}(-1)^t\binom{p+1}{t}E(k-t\ell)=0`$ for $`k\ge(p+1)\ell`$, i.e. for each $`\rho`$ the sequence $`u(n)=E(\rho+n\ell)`$, $`n\ge0`$, has vanishing $`(p+1)`$-st forward differences. Thus $`u`$ is a polynomial in $`n`$ of degree $`\le p`$, determined by $`u(0),\dots,u(p)`$, and $`\Pi_\rho`$ exists. The coefficients $`\alpha_{\rho,j}`$ are obtained by interpolating the values $`c_bE(k)-X(k)^p`$ at the $`p+1`$ ranks $`k=\rho+n\ell`$, $`0\le n\le p`$, which are computed from the partition counts $`[q^k]\prod_{i\le b}(1-q^i)^{-1}`$, $`k<(p+1)\ell`$. This exact rational computation gives $`\alpha_{\rho,p}=0`$ for every $`\rho`$ and $`\max_\rho|\alpha_{\rho,j}|\le e_j`$ for $`j<p`$. For $`k\ge0`$ we have $`X>0`$, so (3) follows. For $`k<0`$, $`E(k)=0`$ and $`X_+\le B-4`$, and $`(B-4)^p\le e_0`$ (for $`b\le9`$ the maximum of $`|\alpha_{\rho,0}|`$ already exceeds $`(B-4)^p`$; for $`b=10`$ the table gives $`e_0=51^7=(B-4)^p`$).

$`\square`$

| $`b`$ | $`\ell`$ | $`a_b`$ | $`(e_0,e_1,\dots,e_{p-1})`$; $`m_b`$ |
|---:|---:|---:|:---|
| 5 | 60 | 1394 | $`(735,\ 30)`$; $`m_5=1/2`$ |
| 6 | 60 | 1998 | $`(13637,\ 729,\ 45)`$; $`m_6=4095/2048`$ |
| 7 | 420 | 134 | $`(976752,\ 17920,\ 1536,\ 0)`$; $`m_7=304735/32768`$ |
| 8 | 840 | 182 | $`(185888768/3,\ 1925120,\ 0,\ 8320/3,\ 0)`$; $`m_8=25843125/524288`$ |
| 9 | 2520 | 161 | $`(5594291325,\ 116055800,\ 2436093,\ 113400,\ 1415,\ 0)`$; $`m_9=1261681827/4194304`$ |
| 10 | 2520 | 237 | $`(897410677851,\ 12586480375,\ 482106100,\ 1829583,\ 198450,\ 2681,\ 0)`$; |
|  |  |  | $`m_{10}=280370894475/134217728`$ |

Constants of Section 4: $`\ell=\mathop{\mathrm{lcm}}(1,\dots,b)`$, the threshold $`a_b`$, the constants $`e_j`$ of bound (3) (for $`b\le9`$, $`e_j=\max_\rho|\alpha_{\rho,j}|`$; for $`b=10`$, the same except $`e_0=(B-4)^p`$), and the curvature margin $`m_b`$ of Lemma 4.2.

### B-splines

For $`l\ge1`$ let $`\beta_l`$ be the density of the sum of $`l`$ independent random variables uniform on $`[-\frac12,\frac12]`$ (a centred cardinal B-spline); thus $`\beta_1=\mathbf{1}_{[-1/2,1/2]}`$. For $`l\ge2`$, inclusion–exclusion on the cube $`[0,1]^l`$ cut by $`\sum x_i\le y`$, followed by differentiation, gives
```math
\beta_l(z)=\frac1{(l-1)!}\sum_{r=0}^{l}(-1)^r\binom lr\Bigl(z+\frac l2-r\Bigr)_+^{l-1}.
```
The function $`\beta_l`$ is even; $`\beta_{l+1}(z)=\int_{z-1/2}^{z+1/2}\beta_l`$, so $`\beta_{l+1}'(z)=\beta_l(z+\frac12)-\beta_l(z-\frac12)`$ (everywhere if $`l\ge2`$); by induction from $`\beta_1`$, $`\beta_l`$ is nonincreasing on $`[0,\infty)`$, and $`\beta_l`$ is of class $`C^{l-2}`$ for $`l\ge2`$. For $`l\ge4`$,
```math
\beta_l''(z)=\frac1{(l-3)!}\sum_{r=0}^{l}(-1)^r\binom lr\Bigl(z+\frac l2-r\Bigr)_+^{l-3}
=\beta_{l-2}(z+1)-2\beta_{l-2}(z)+\beta_{l-2}(z-1).
```

**Lemma 4.2.** Let $`5\le b\le10`$, $`0\le\delta\le1`$ and $`0\le x\le\delta/2`$. Then
```math
p!\bigl(\beta_b''(x)+\beta_b''(x-\delta)\bigr)\le-m_b,\qquad
m_b=2\,p!\min_{0\le i<16}\Bigl(\beta_{b-2}\bigl(\tfrac{i+1}{16}\bigr)-\beta_{b-2}\bigl(1+\tfrac{i}{16}\bigr)\Bigr),
```
and the values of $`m_b`$ are those of Table 1; in particular $`m_b>0`$.

*Proof.* Since $`\beta_b''(z)=\beta_{b-1}'(z+\frac12)-\beta_{b-1}'(z-\frac12)`$,
```math
\beta_b''(x)+\beta_b''(x-\delta)=\Bigl[\beta_{b-1}'\bigl(x+\tfrac12\bigr)-\beta_{b-1}'\bigl(x-\delta-\tfrac12\bigr)\Bigr]
+\Bigl[\beta_{b-1}'\bigl(x-\delta+\tfrac12\bigr)-\beta_{b-1}'\bigl(x-\tfrac12\bigr)\Bigr].
```
In the second bracket, $`-\frac12\le x-\frac12\le x-\delta+\frac12\le\frac12`$. For $`|z|\le\frac12`$ we have $`|z\pm1|\ge|z|`$, so $`\beta_{b-1}''(z)=\beta_{b-3}(z+1)-2\beta_{b-3}(z)+\beta_{b-3}(z-1)\le0`$ ($`\beta_{b-3}`$ is even and nonincreasing on $`[0,\infty)`$). Thus $`\beta_{b-1}'`$ is nonincreasing on $`[-\frac12,\frac12]`$ and the second bracket is $`\le0`$. In the first bracket, $`u=x+\frac12\in[\frac12,1]`$ and $`w=-(x-\delta-\frac12)\in[\frac12,\frac32]`$; as $`\beta_{b-1}'`$ is odd, the bracket equals $`\beta_{b-1}'(u)+\beta_{b-1}'(w)`$. For $`z\in[\frac12,\frac32]`$, choose $`i`$ with $`z-\frac12\in[\frac i{16},\frac{i+1}{16}]`$; then, $`\beta_{b-2}`$ being nonincreasing on $`[0,\infty)`$,
```math
-\beta_{b-1}'(z)=\beta_{b-2}(z-\tfrac12)-\beta_{b-2}(z+\tfrac12)\ge \beta_{b-2}\bigl(\tfrac{i+1}{16}\bigr)-\beta_{b-2}\bigl(1+\tfrac i{16}\bigr).
```
Adding the bounds for $`z=u`$ and $`z=w`$ gives the inequality. The values of $`m_b`$ are exact rational evaluations of the piecewise polynomial $`\beta_{b-2}`$.

$`\square`$

### The middle regime

**Proposition 4.3.** Let $`5\le b\le10`$ and $`a\ge a_b`$ (Table 1). Then $`(1+q^d)G(a,b)`$ is unimodal for every $`1\le d\le a+1`$, and (1) holds for $`(a,b,d)`$.

*Proof.* Let $`P=(1+q^d)G(a,b)`$, palindromic of degree $`ab+d`$, and $`\Delta^2P(k)=P_{k+1}-2P_k+P_{k-1}`$. We first show that
```math
\Delta^2P(k)<0\qquad\text{for }\lceil ab/2\rceil\le k\le K:=\lfloor(ab+d)/2\rfloor .
```
We have $`\Delta^2P(k)=[q^{k+1}](1-q)^2G(a,b)+[q^{k+1-d}](1-q)^2G(a,b)`$. Fix $`v\in\{k+1,k+1-d\}`$. For $`J\subseteq\{1,\dots,b\}`$ with $`|J|=r`$, the argument $`k'=v-\sum_{i\in J}(a+i)`$ of $`E`$ satisfies
```math
X(k')=X_r-c_J,\qquad X_r=2v+B-2-rH,\qquad c_J=\sum_{i\in J}(2i-b-1).
```
Since $`2v+B-2\le2k+B\le ab+d+B=bH/2+d`$ and $`d\le a+1\le H/2`$, we have $`X_r\le(\frac{b+1}2-r)H`$; also $`|c_J|\le r(b-r)`$. Put $`U_r=(\frac{b+1}2-r)H+r(b-r)`$. If $`r>\frac{b+1}2`$, then, as $`a\ge a_b\ge b^2`$, $`U_r\le-\frac H2+\frac{b^2}4<0`$; thus $`X(k')<0`$, so $`k'<0`$, $`E(k')=0`$ and $`X(k')_+=0`$, and these subsets contribute nothing, neither to the exact sum nor to its approximations below. For $`r\le\frac{b+1}2`$, both $`X_r`$ and $`X_r-c_J`$ are $`\le U_r`$, and $`U_r\ge0`$. By (3),
```math
c_b\,E(k')=(X_r-c_J)_+^p+\varepsilon_J,\qquad|\varepsilon_J|\le\sum_{j\lt p}e_jU_r^j .
```
Let $`\varphi(y)=y_+^p`$. For $`p\ge3`$, $`\varphi''(y)=p(p-1)y_+^{p-2}`$, so by Taylor’s formula $`|\varphi(X_r-c)-\varphi(X_r)+c\varphi'(X_r)|\le\binom p2c^2U_r^{p-2}`$ whenever all points between $`X_r`$ and $`X_r-c`$ are $`\le U_r`$; for $`p=2`$ the same bound holds with $`U_r^0=1`$, because $`\varphi'`$ is $`2`$-Lipschitz. By the symmetry $`i\mapsto b+1-i`$, $`\sum_{|J|=r}c_J=0`$, so the linear terms cancel, and $`\sum_{|J|=r}c_J^2=\binom{b-2}{r-1}\frac{b(b^2-1)}3`$ (expand the square, using $`\sum_{i=1}^b(2i-b-1)=0`$ and $`\sum_{i=1}^b(2i-b-1)^2=b(b^2-1)/3`$). Hence
```math
\Bigl|c_b\,[q^v](1-q)^2G(a,b)-\sum_{r=0}^{b}(-1)^r\binom br(X_r)_+^p\Bigr|\le H^pR_b(H),
```
```math
R_b(H)=H^{-p}\!\!\sum_{0\le r\le(b+1)/2}\Bigl(\binom br\sum_{j=0}^{p-1}e_jU_r^j
+\binom p2\binom{b-2}{r-1}\frac{b(b^2-1)}3\,U_r^{p-2}\Bigr),
```
with $`\binom{b-2}{-1}=0`$ (the terms $`r>(b+1)/2`$ of the main sum vanish since $`X_r<0`$). Writing $`H^{-p}U_r^j=H^{j-p}\bigl(\frac{b+1}2-r+\frac{r(b-r)}H\bigr)^j`$, each term of $`R_b(H)`$ is nonincreasing in $`H`$.

For the main term, put $`z=(2v+B-2)/H-b/2`$; then $`X_r=H(z+\frac b2-r)`$ and, by the formula for $`\beta_b''`$, $`\sum_r(-1)^r\binom br(X_r)_+^p=H^p\,p!\,\beta_b''(z)`$. For $`v=k+1`$ we get $`z=x:=(2k-ab)/H`$, and for $`v=k+1-d`$ we get $`z=x-\delta`$ with $`\delta=2d/H`$. In the range considered, $`0\le x\le\delta/2`$ and $`\delta\le2(a+1)/(2a+b+1)\le1`$. By Lemma 4.2,
```math
c_b\,\Delta^2P(k)\le H^p\bigl(-m_b+2R_b(H)\bigr).
```
For $`a=a_b`$ one checks $`2R_b(2a_b+b+1)<m_b`$ by an exact rational computation ($`a_b`$ is the least $`a\ge b^2`$ for which this holds); by monotonicity it holds for all $`a\ge a_b`$. Hence $`\Delta^2P(k)<0`$ in the range.

Now let $`\Delta_k=P_k-P_{k-1}`$. By palindromicity, $`\Delta^2P(K)=-2\Delta_K`$ if $`ab+d`$ is even and $`\Delta^2P(K)=-\Delta_K`$ if $`ab+d`$ is odd, so $`\Delta_K>0`$. For $`\lfloor ab/2\rfloor<k<K`$, $`\Delta_k=\Delta_{k+1}-\Delta^2P(k)>\Delta_{k+1}`$, so by descending induction $`\Delta_k>0`$ on the band $`\lfloor ab/2\rfloor<k\le K`$. By Lemma 2.6 (with $`Q=G(a,b)`$), $`P`$ is unimodal; multiplying by $`(1+q)^\sigma`$ preserves this (Lemma 2.2).

$`\square`$

## 5. Heights at least eleven: Fourier estimates

In this section $`a\ge b\ge8`$, $`N=a+b`$, $`D=ab`$, and $`\mathop{\mathrm{sinc}} u=\sin u/u`$ ($`\mathop{\mathrm{sinc}}0=1`$). We prove:

**Proposition 5.1.** Let $`b\ge11`$ and $`a\ge b`$, and if $`b\le35`$ assume moreover $`a\ge a_b`$, where
```math
\begin{array}{c|cccccc}
b&11&12&13&14&15\text{--}17&18\text{--}35\\\hline
T&10&8&7&6&5&4
\\ a_b=(T^2-1)b&1089&756&624&490&24b&15b
\end{array}
```
Then $`(1+q^d)G(a,b)`$ is unimodal for every $`1\le d\le a+1`$, and (1) holds for $`(a,b,d)`$.

### The Fourier formula

Let $`S`$ be the sum of a uniformly random $`b`$-subset of $`\{0,\dots,N-1\}`$. By the bijection in the proof of Lemma 2.3, $`\Pr(S-\binom b2=k)=G_k(a,b)/\binom Nb`$, and $`S`$ has mean $`\binom b2+\frac D2`$. Let $`\phi(t)=\mathbb E\,e^{it(S-\binom b2-D/2)}`$. Since $`G(a,b)=\prod_{j=1}^b(1-q^{a+j})/(1-q^j)`$ and $`1-e^{i\theta}=-2i\sin(\theta/2)e^{i\theta/2}`$, and since $`\prod_{j}\frac{a+j}j=\binom Nb`$,
```math
\phi(t)=\binom Nb^{-1}\prod_{j=1}^{b}\frac{\sin((a+j)t/2)}{\sin(jt/2)}
=\prod_{j=1}^b\frac{\mathop{\mathrm{sinc}}((a+j)t/2)}{\mathop{\mathrm{sinc}}(jt/2)},
```
with the limiting values at the removable singularities. Thus $`\phi`$ is real and even.

Let $`P=(1+q^d)G(a,b)`$ and $`\Delta_k=P_k-P_{k-1}`$. The numbers $`P_k/(2\binom Nb)`$ form a probability distribution, symmetric about $`c=(D+d)/2`$, with centred characteristic function $`\psi(t)=\cos(dt/2)\phi(t)`$. Fourier inversion on $`\mathbb{Z}`$ gives $`P_k/(2\binom Nb)=\frac1\pi\int_0^\pi\psi(t)\cos((k-c)t)\,dt`$, and $`\cos((k-c)t)-\cos((k-1-c)t)=2\sin(zt)\sin(t/2)`$ with $`z=c+\frac12-k`$. Hence
```math
\tag{4}
\frac{\Delta_k}{2\binom Nb}=\frac2\pi\int_0^\pi\sin(zt)\sin(t/2)\cos(dt/2)\,\phi(t)\,dt,\qquad z=\frac{D+d+1}2-k .
```
By Lemma 2.6 (with $`Q=G(a,b)`$) it suffices to show that the integral is positive for $`\lfloor D/2\rfloor<k\le\lfloor(D+d)/2\rfloor`$, that is, for $`\frac12\le z\le\frac d2`$. Write $`I=\int_0^\pi g`$ for the integral in (4), $`g`$ being the integrand; we compare the pieces of $`I`$ after division by $`z\,N^{-3}b^{-3/2}`$ (“normalised contributions”). We have $`|g(t)|\le\frac{zt^2}2|\phi(t)|`$.

### The positive arc

Let $`t_p=\pi/(a+1)`$. On $`[0,t_p]`$, $`g\ge0`$: indeed $`zt\le\frac d2t_p\le\frac\pi2`$, $`dt/2\le\frac\pi2`$, and every numerator $`\mathop{\mathrm{sinc}}((a+j)t/2)`$ is positive because $`Nt_p<2\pi`$, while the denominators are positive. Let $`t_0=4/(N\sqrt b)\le t_p`$ (as $`4(a+1)\le\pi N\sqrt b`$). For $`0\le t\le t_0`$ we have $`(a+j)t/2\le2/\sqrt b\le1`$, $`\mathop{\mathrm{sinc}} u\ge1-u^2/6`$ and $`\mathop{\mathrm{sinc}}(jt/2)\le1`$, hence $`\phi(t)\ge\prod_j(1-(a+j)^2t^2/24)\ge1-bN^2t^2/24\ge0`$. Also $`zt\le2/\sqrt b`$, so $`\sin(zt)\ge(1-\frac2{3b})zt`$; similarly $`\sin(t/2)\ge(1-\frac2{3b})\frac t2`$ and $`\cos(dt/2)\ge1-\frac2b`$. Integrating,
```math
\int_0^{t_0}g\ge K_b\,\frac z2\int_0^{t_0}t^2\Bigl(1-\frac{bN^2t^2}{24}\Bigr)dt=K_b\,\frac{z}{N^3b^{3/2}}\cdot\frac{32}5,
\qquad K_b=\Bigl(1-\frac2{3b}\Bigr)^2\Bigl(1-\frac2b\Bigr),
```
so the normalised contribution of $`[0,t_p]`$ is at least
```math
\tag{5}
\frac{32}5\Bigl(1-\frac2{3b}\Bigr)^2\Bigl(1-\frac2b\Bigr)\ \ge\ \frac{32}{5}\cdot\frac{121}{144}\cdot\frac34=\frac{121}{30}>4\qquad(b\ge8).
```
It remains to show that the normalised contributions of $`[t_p,\pi]`$ have absolute value less than $`4`$ in total.

### The first tail

**Lemma 5.2.** For $`0\le v\le u\le\pi`$, $`\mathop{\mathrm{sinc}} u\le\mathop{\mathrm{sinc}} v\cdot e^{-(u^2-v^2)/6}`$.

*Proof.* On $`[0,\pi]`$, $`\sin x-x\cos x\ge0`$ (its derivative is $`x\sin x`$), and the derivative of $`\sin x-x\cos x-\frac{x^2}3\sin x`$ is $`\frac x3(\sin x-x\cos x)\ge0`$. Hence $`\frac1x-\cot x\ge\frac x3`$ on $`(0,\pi)`$, that is, $`(\log\mathop{\mathrm{sinc}})'(x)\le-x/3`$; integrate from $`v`$ to $`u`$ if $`u<\pi`$. For $`u=\pi`$ the left-hand side vanishes.

$`\square`$

For $`0<t\le2\pi/N`$, all arguments $`(a+j)t/2`$ are $`\le\pi`$, and Lemma 5.2 gives $`0\le\phi(t)\le\exp\bigl(-\frac{t^2}{24}\sum_j((a+j)^2-j^2)\bigr)=e^{-ab(N+1)t^2/24}`$. Substituting $`y=Nt`$ and putting $`L=Nt_p\in[\pi,2\pi)`$, $`c=ab(N+1)/(24N^2)`$, the normalised contribution of $`[t_p,2\pi/N]`$ is at most
```math
\frac{b^{3/2}}2\int_L^\infty y^2e^{-cy^2}dy\le\frac{b^{3/2}}2\Bigl(\frac L{2c}+\frac1{4c^2L}\Bigr)e^{-cL^2},
```
by an integration by parts and $`\int_L^\infty e^{-cy^2}dy\le e^{-cL^2}/(2cL)`$. Let $`W\le a/N`$. Then $`L\le\pi/W`$, $`c\ge Wb/24`$, $`L\ge\pi`$, and $`cL^2=\frac{\pi^2ab(N+1)}{24(a+1)^2}\ge\frac{b\pi^2}{24}`$ because $`a(N+1)\ge(a+1)^2`$. Since $`e^{\pi^2/24}>\frac32`$ (from $`\pi^2/24>0.41`$ and the first four terms of the exponential series), the normalised contribution of $`[t_p,2\pi/N]`$ is at most
```math
\tag{6}
\mathcal{T}_1(W)=\frac{6\pi\sqrt b+72/(\pi\sqrt b)}{W^2}\Bigl(\frac23\Bigr)^b .
```

### A bound far from zero

Let $`u=N/b`$ and $`s=a/b=u-1\ge1`$, and let $`A_N(t)=N^{-1}\sum_{j=0}^{N-1}e^{ijt}`$; for $`0<t\le\pi`$, $`|A_N(t)|\le1/(N\sin(t/2))`$. Up to a factor of modulus $`1`$, $`\binom Nb\phi(t)`$ is the coefficient of $`X^b`$ in $`F(X)=\prod_{j=0}^{N-1}(1+Xe^{ijt})`$. By Cauchy’s estimate on $`|X|=r`$ and the arithmetic–geometric mean inequality applied to the $`N`$ numbers $`|1+Xe^{ijt}|^2=1+r^2+2\,\mathrm{Re}(Xe^{ijt})`$, whose mean is $`1+r^2+2\,\mathrm{Re}(XA_N(t))\le1+r^2+2r|A_N(t)|`$,
```math
|\phi(t)|\le\frac{r^{-b}}{\binom Nb}\bigl(1+r^2+2r|A_N(t)|\bigr)^{N/2}.
```
By Robbins’ form of Stirling’s formula [Robbins], $`n!=\sqrt{2\pi n}(n/e)^ne^{\eta_n}`$ with $`0<\eta_n<1/(12n)`$; hence $`\binom Nb=\sqrt{\frac N{2\pi ab}}\,\frac{N^N}{a^ab^b}\,e^{\eta_N-\eta_a-\eta_b}\ge\frac{e^{-1/(6b)}}{\sqrt{2\pi b}}\,u^b(1+\tfrac1s)^a
\ge\frac{u^b(1+1/s)^a}{3\sqrt b}`$ for $`a\ge b\ge8`$. Choosing $`r=1/\sqrt s`$, writing $`1+r^2+2r|A_N|=(1+r^2)(1+\frac{2r|A_N|}{1+r^2})`$ and using $`1+x\le e^x`$, we obtain
```math
\tag{7}
|\phi(t)|\le3\sqrt b\;u^{-b/2}\Bigl(1+\frac1s\Bigr)^{-sb/2}\exp\bigl(b\sqrt s\,|A_N(t)|\bigr)\qquad(0\lt t\le\pi).
```

### The uniform case $`b\ge36`$

Here $`W=\frac12\le a/N`$ is admissible in (6).

*Second tail $`[2\pi/N,\pi/b]`$.* The denominators satisfy $`jt/2\le\pi/2`$, so $`\mathop{\mathrm{sinc}}(jt/2)\ge2/\pi`$. If $`(a+j)t/2<\pi`$, Lemma 5.2 bounds the $`j`$-th quotient by $`e^{-\pi^2/24}<\frac23`$, because $`((a+j)^2-j^2)t^2/4\ge(at/2)^2\ge(\pi a/N)^2\ge\pi^2/4`$. Otherwise the quotient is at most $`\frac{1/\pi}{2/\pi}=\frac12`$. Each quotient is also at most $`\frac\pi{2}\cdot\frac{2}{at}\le\frac{2\pi}{y}`$, $`y=Nt`$. Keeping four quotients for the decay in $`y`$, the normalised contribution is at most
```math
\mathcal{T}_2=\frac{b^{3/2}}2\Bigl(\frac23\Bigr)^{b-4}\int_{2\pi}^\infty y^2\Bigl(\frac{2\pi}y\Bigr)^4dy=4\pi^3b^{3/2}\Bigl(\frac23\Bigr)^{b-4}.
```

*Far slices.* For $`t\ge\lambda\pi/b`$ we have $`N\sin(t/2)\ge u\cdot b\sin(\lambda\pi/(2b))`$, and $`b\sin(\lambda\pi/(2b))`$ increases with $`b`$; for $`(\lambda,C)=(1,\frac23),(2,\frac13),(4,\frac15),(8,\frac1{10})`$ its values at $`b=4,6,8,16`$ respectively are at least $`1/C`$, so $`|A_N(t)|\le C/u`$. In (7), $`s\log(1+\frac1s)\ge\log2`$ for $`s\ge1`$ (the left side increases with $`s`$) and $`\sqrt s/u\le\frac12`$, so $`|\phi(t)|\le3\sqrt b\,(2u)^{-b/2}e^{Cb/2}`$. The normalised contribution of $`[\lambda\pi/b,\mu\pi/b]`$ is then at most $`\frac{N^3b^{3/2}}2\cdot\frac{(\mu^3-\lambda^3)\pi^3}{3b^3}\cdot3\sqrt b\,(2u)^{-b/2}e^{Cb/2}`$, and since $`u^{3-b/2}\le2^{3-b/2}`$, this is at most
```math
4\pi^3b^2(\mu^3-\lambda^3)q_\lambda^b,\qquad(\lambda,\mu)\in\{(1,2),(2,4),(4,8)\},\quad (q_1,q_2,q_4)=\Bigl(\frac7{10},\frac35,\frac59\Bigr),
```
and similarly the contribution of $`[8\pi/b,\pi]`$ is at most $`4\pi^3b^5(\frac{10}{19})^b`$. Here $`q\ge e^{C/2}/2`$ in each case: $`e^{1/6}\le\frac65`$, $`e^{1/10}\le\frac{10}9`$ and $`e^{1/20}\le\frac{20}{19}`$ follow from $`e^x\le(1-x)^{-1}`$, and $`e^{1/3}<\frac75`$ from $`e<\frac{87}{32}<(\frac75)^3`$, where $`e<\frac{87}{32}`$ is obtained by bounding the tail of the exponential series from the term $`1/4!`$ by a geometric series.

*Conclusion.* At $`b=36`$, with $`\pi\le\frac{22}7`$ in the numerators and $`\pi\ge3`$ in the denominators, the sum of $`\mathcal{T}_1(\frac12)`$, $`\mathcal{T}_2`$ and the four slice bounds is less than $`\frac{3882}{1000}<4`$ (exact rational computation; the largest term is the slice $`(1,2)`$, about $`2.99`$). Each of these bounds has the form $`b^\kappa q^b`$ (or a sum of two such terms) with $`\kappa\le5`$ and $`q\le\frac7{10}`$, and $`(37/36)^5\cdot\frac7{10}<1`$, so each is decreasing for $`b\ge36`$. Together with (5), this proves $`I>0`$ for all $`b\ge36`$ and $`a\ge b`$.

### The elongated case $`11\le b\le35`$

Assume $`u\ge T^2`$ for an integer $`T\ge4`$; then $`a/N=1-1/u\ge\frac{15}{16}`$, and the first tail is at most $`\mathcal{T}_1(\frac{15}{16})`$.

*Second tail $`[2\pi/N,\pi/(2b)]`$.* Here $`jt/2\le\pi/4`$ and $`\mathop{\mathrm{sinc}}(jt/2)\ge1-\pi^2/96\ge\frac89`$. Let $`x=(a+j)t/2\ge\frac{15}{16}\pi`$. If $`x<\pi`$, Lemma 5.2 bounds the quotient by $`e^{-(15/16)^2\pi^2/6}<\frac3{10}`$. If $`x\ge\pi`$, then $`|\sin x|/x\le\frac14`$ (for $`x\in[\pi,4]`$, $`|\sin x|\le x-\pi\le x/4`$, and for $`x\ge4`$, $`|\sin x|\le1\le x/4`$), so the quotient is at most $`\frac14\cdot\frac98=\frac{9}{32}<\frac3{10}`$. Each quotient is also at most $`\frac98\cdot\frac2{at}\le\frac98\cdot\frac{32}{15y}=\frac{12}{5y}`$. Hence the normalised contribution is at most
```math
\frac{b^{3/2}}2\int_0^\infty y^2\min\Bigl(\frac3{10},\frac{12}{5y}\Bigr)^bdy=\frac{b^{3/2}}2\,8^3\Bigl(\frac3{10}\Bigr)^b\Bigl(\frac13+\frac1{b-3}\Bigr).
```
With (6), the first and second tails sum to less than $`2`$ for $`11\le b\le35`$ (rational comparisons, with rational bounds for $`\pi`$ and $`\sqrt b`$; the largest value, about $`0.93`$, occurs at $`b=11`$).

*Far tail $`[\pi/(2b),\pi]`$.* Here $`|A_N(t)|\le\frac4{3u}`$, because $`b\sin(\pi/(4b))\ge\frac34`$ for $`b\ge8`$ (from $`\sin x\ge x-x^3/6`$). Moreover $`s\log(1+\frac1s)\ge\frac s{s+1}=\frac aN\ge\frac{15}{16}`$, so $`(1+\frac1s)^{-s/2}\le e^{-15/32}<\frac23`$, and $`\sqrt s\,|A_N(t)|\le\frac4{3\sqrt u}\le\frac4{3T}`$. Using (7), $`e^{4/(3T)}\le(1-\frac4{3T})^{-1}`$ and $`u^{3-b/2}\le T^{6-b}`$, the normalised contribution is at most
```math
\tag{8}
\frac{\pi^3}2\,b^5\,T^{6-b}\left(\frac{2/3}{1-4/(3T)}\right)^b .
```
For each $`11\le b\le35`$, the value of $`T`$ in Proposition 5.1 is the least integer $`T\ge4`$ for which (8), with $`\pi\le\frac{22}7`$, is less than $`2`$ (rational comparisons). Since $`u\ge T^2`$ is equivalent to $`a\ge(T^2-1)b=a_b`$, the total of the normalised tails is less than $`4`$ for $`a\ge a_b`$, and (5) gives $`I>0`$.

*Proof of Proposition 5.1.* In both cases $`I>0`$ for $`\frac12\le z\le\frac d2`$, hence $`\Delta_k>0`$ on the band, and $`(1+q^d)G(a,b)`$ is unimodal by Lemma 2.6; Lemma 2.2 gives (1).

$`\square`$

## 6. The finite range

Let $`a_4^*=140`$ and $`a_b^*=a_b`$ for $`5\le b\le35`$ (Table 1 and Proposition 5.1). For $`b=4`$, Proposition 3.1 leaves only the widths $`a<134`$; we take $`a_4^*=140`$ because this is the range covered by the formal verification (Section 7).

**Proposition 6.1.** For $`4\le b\le35`$, $`b\le a<a_b^*`$ and $`d\in\{b+1,a+1\}`$, the polynomial $`P_{a,b,d}`$ is unimodal.

This is a finite statement: it concerns $`14\,888`$ rectangles $`(a,b)`$ and $`29\,744`$ triples $`(a,b,d)`$ (the two shifts coincide when $`a=b`$), with $`a\le1997`$. It was verified by an exact computation, which has been carried out inside the Lean formalisation and checked by the Lean kernel (Section 7). We describe the method.

By Lemma 2.6 applied to $`Q=(1+q)^\sigma G(a,b)`$, $`D'=ab+\sigma`$, it suffices to check
```math
P_{k-1}\le P_k\qquad\text{for }\Bigl\lfloor\frac{ab+\sigma}2\Bigr\rfloor\lt k\le\Bigl\lfloor\frac{ab+\sigma+d}2\Bigr\rfloor,\qquad P=P_{a,b,d}.
```
The polynomials $`G(a,b)`$ are computed exactly, width by width, by the $`q`$-Pascal rule $`G(a+1,b)=G(a,b)+q^{a+1}G(a+1,b-1)`$ with $`G(a,0)=1`$. Polynomials with nonnegative integer coefficients are stored as single integers by Kronecker substitution, $`R\mapsto R(2^W)`$, so that each coefficient occupies a slot of $`W`$ bits; the Pascal rule and the products by $`1+q`$ and $`1+q^d`$ then become shifts and additions of integers. All coefficients of $`P_{a,b,d}`$ are at most $`P_{a,b,d}(1)\le4\binom{a+b}b`$, and the computation checks $`4\binom{a+b}b<2^{W-1}`$ for every rectangle, so no carry occurs between slots. The monotonicity of $`L`$ consecutive coefficients of $`P`$ starting at rank $`s_0`$ is tested at once: if $`x`$ is the integer formed by the slots $`s_0,\dots,s_0+L`$ of $`P(2^W)`$ and $`M=\sum_{j<L}2^{W-1}2^{Wj}`$, then each slot of $`(x\gg W)+M-(x\bmod2^{WL})`$ contains $`P_{s_0+j+1}+2^{W-1}-P_{s_0+j}`$, and its top bit is set exactly when $`P_{s_0+j}\le P_{s_0+j+1}`$; the test is $`\bigl((x\gg W)+M-(x\bmod2^{WL})\bigr)\mathbin{\&}M=M`$. The sweep uses $`W=190`$ for $`a<525`$, $`W=93`$ for $`525\le a<1089`$ (where only $`b\le13`$ is needed) and $`W=60`$ for $`1089\le a<1998`$ (where only $`b\le6`$ is needed). No violation occurs, which proves Proposition 6.1.

*Proof of Theorems 1.3 and 1.2.* Let $`a\ge b\ge1`$ and $`d\in\{b+1,a+1\}`$. If $`b\le3`$, or $`b=4`$ and $`a\ge134`$, apply Proposition 3.1. If $`5\le b\le10`$ and $`a\ge a_b`$, apply Proposition 4.3. If $`b\ge11`$ and either $`b\ge36`$ or $`a\ge a_b`$, apply Proposition 5.1. In the remaining cases $`4\le b\le35`$ and $`b\le a<a_b^*`$, apply Proposition 6.1. This proves Theorem 1.3, and Proposition 2.4 gives Theorem 1.2.

$`\square`$

## 7. Computer verification and formalisation

### Computations

Besides the sweep of Section 6, the proof uses finite exact computations: the constants $`e_j`$ of Lemma 4.1 (interpolation over the $`\ell`$ residue classes modulo $`\ell\le2520`$), the margins $`m_b`$ of Lemma 4.2, the comparisons $`2R_b(H)<m_b`$ at $`a=a_b`$, and the rational comparisons of Section 5. They involve only integers and rational numbers. All the data needed to repeat them are given in Table 1 and in the formulas of Sections 4–5.

### Formalisation

Conjecture 1.1 has been formalised and proved in the Lean 4 proof assistant [Lean] on top of the Mathlib library [Mathlib]. The formal statement defines the Gaussian binomial coefficient $`{m \brack k}_q\in\mathbb{N}[X]`$ by the $`q`$-Pascal rule $`{m+1 \brack k+1}_q={m \brack k}_q+q^{k+1}{m \brack k+1}_q`$ (with $`{m \brack 0}_q=1`$ and $`{0 \brack k+1}_q=0`$), $`{[j]_q}=\sum_{i<j}q^i`$, and calls $`R\in\mathbb{N}[X]`$ unimodal if there is $`c`$ such that the coefficients of $`R`$ increase weakly up to index $`c`$ and decrease weakly from index $`c`$ on. The statement `JinNebel.Conjecture` is: for all $`m,n`$ with $`1\le n\le m`$, if $`n`$ is odd then $`(1+X^n){m \brack n-1}_q`$ is unimodal, and if $`n`$ is even then $`(1+X^n){[j]_q}{m \brack n-1}_q`$ is unimodal for every even $`j\ge2`$. It is proved as `theorem JinNebel.main : JinNebel.Conjecture`; the only axioms used are the standard ones (`propext`, `Classical.choice`, `Quot.sound`), and the development (about $`6500`$ lines) compiles without warnings.

The development uses no unverified code execution: there is no `native_decide` (nor `Lean.ofReduceBool`, `implemented_by` or `extern`). The finite computations are performed by the kernel itself (`decide +kernel`) on natural-number and integer literals, whose arithmetic the kernel evaluates with GMP: the sweep of Section 6 is a verified checker (its soundness is a Lean theorem) run on five chunks of widths, in less than a minute; the bound (3) is verified for $`5\le b\le10`$ over all residue classes by a second verified checker (Newton interpolation on each class from the partition counts), in about four minutes; the rational comparisons of Sections 4 and 5 are checked by `decide +kernel` or `norm_num`.

The formal proof follows Sections 2–6, with the following differences.

1.  *Shifts.* The reduction is formalised from (1) for $`d\in\{b+1,a+1\}`$ only, as in Theorem 1.3. Heights $`b\le2`$ and the estimates of the analytic regimes (Propositions 4.3 and 5.1) are formalised for all $`1\le d\le a+1`$; heights $`3`$ and $`4`$ and the finite range only for $`d\in\{b+1,a+1\}`$.

2.  *Small heights.* For $`b\le3`$ the coefficients of $`(1-q)G(a,b)`$ below rank $`2a+3`$ are given by closed formulas in Presburger arithmetic (with divisions by constants), proved by strong induction from $`\prod_{i=2}^b(1-q^i)\cdot(1-q)G(a,b)=\prod_{i=1}^b(1-q^{a+i})`$; the factor $`(1+q)^\sigma`$ is taken into account by adding two consecutive coefficients, and the inequalities (2) are then decided by `omega` (for $`b=3`$, after splitting according to the residues of $`a`$ and of the rank modulo $`6`$), so that the case analysis in the proof of Proposition 3.1 is not reproduced. For $`b=4`$ the formula for the steps $`H(k)-H(k-h)`$ is the same, but the inequalities are obtained by pairing the steps at the ranks $`k`$ and $`k_s+k_t+h-k`$ instead of averaging them; this needs $`a\ge140`$ instead of $`a\ge134`$, and the widths $`4\le a<140`$ are covered by the finite sweep (hence $`a_4^*=140`$ in Section 6).

3.  *Middle regime.* Bound (3) is checked by the kernel with the constants $`e_j`$ of Table 1 (multiplied by $`(2\ell)^pp!`$, which makes them integers), except that for $`b=10`$ the smaller value $`e_0=\max_\rho|\alpha_{\rho,0}|=625\,501\,169\,250`$ is used, the indices $`k<0`$ being checked directly ($`X^p\le\sum_{j<p}e_jX^j`$ for $`1\le X\le B-4`$). The thresholds $`a_b`$ are the same. The final step uses, instead of the margin $`m_b`$, three one-dimensional bounds for $`h(y)=\sum_{r<b}(-1)^r\binom{b-1}{r}(y-r)_+^p`$ and for its analogue with exponent $`p-1`$, on the intervals corresponding to $`u=x+\frac12\in[\frac12,1]`$, $`w\in[\frac12,\frac32]`$ and $`|z|\le\frac12`$ in the proof of Lemma 4.2; they are verified on rational grids by the kernel, with Lipschitz corrections. The monotonicity of $`\beta_{b-1}'`$ on $`[-\frac12,\frac12]`$ is replaced by a discrete version (an integer step and a Taylor bound), the Taylor bound is proved algebraically, and $`U_r`$ is replaced by the sharper $`U_J=(\frac{b+1}2-|J|)H+\max(-c_J,0)`$. Only the weak inequality $`\Delta^2P(k)\le0`$ on the band is formalised; it suffices for unimodality.

4.  *Fourier regime.* The coefficient extraction leading to (7) averages over roots of unity instead of integrating over a circle. Stirling’s formula is used in the form of Mathlib, which gives the constant $`e\sqrt b`$ instead of $`3\sqrt b`$ in (7). In the elongated case, the base $`\frac{2/3}{1-4/(3T)}`$ of (8) is replaced by a sharper one, obtained from a series lower bound for $`e^{15/16-8/(3T)}`$; in the uniform case $`\sqrt b\le b/6`$ is used for $`b\ge36`$. The numerical comparisons use $`3.14<\pi<3.15`$ and $`e<2.7183`$. The thresholds are the same. Only the weak inequality $`I\ge0`$ is formalised; it suffices for unimodality.

5.  *Sylvester’s theorem* is proved by an $`\mathfrak{sl}_2`$ argument in a different model. Instead of $`\bigwedge^b\mathbb{C}^{a+b}`$, the formal proof uses the homogeneous polynomials of degree $`b`$ in $`a+1`$ variables $`x_0,\dots,x_a`$ over $`\mathbb Q`$, whose monomials of weight $`k=\sum_ii\alpha_i`$ are counted by $`G_k(a,b)`$, with $`E=\sum_i(i+1)(a-i)x_{i+1}\partial_i`$, $`F=\sum_ix_i\partial_{i+1}`$ and $`H=[E,F]`$ acting as derivations. The injectivity of $`E`$ below the middle weight is deduced from the commutation relations (a vector of negative weight killed by $`E`$ and by a power of $`F`$ vanishes) instead of the adjointness of $`E`$ and $`F`$.

The development is available at <https://github.com/Krabs-dev/jin-nebel-lean> and archived as [doi:10.5281/zenodo.24805380](https://doi.org/10.5281/zenodo.24805380).

## 8. Final remarks

**Question 8.1.** Is there a proof of Conjecture 1.1, or of (1), that avoids computer verification, for instance by an explicit injection between the centred intervals (or symmetric chains) of the box $`b\times a`$ that proves the reflected inequalities (2)?

**Remark 8.2.** The proof shows more than unimodality in most of the range: in the analytic regimes, the differences $`P_k-P_{k-1}`$ of $`(1+q^d)G(a,b)`$ are strictly positive on the whole band $`\lfloor ab/2\rfloor<k\le\lfloor(ab+d)/2\rfloor`$, for every $`1\le d\le a+1`$. Whether the analytic thresholds of Sections 4 and 5 can be lowered substantially (they are far from what the computations suggest) is a question we have not pursued.

## Declaration of generative AI use

The proof presented here was found by autonomous research agents based on OpenAI Codex (model GPT-6.2): the argument was found and written up by one agent and checked by a second, independent one. Large language models of the Claude family (Anthropic) were used as follows: Claude Opus 5.5 for the Lean formalisation and to assist with the drafting of the text; Claude Fable 5.2 for a critical review of the text and of the formalisation, for the correction of the text, and for an independent recomputation of the numerical data (the constants and thresholds of Sections 4 and 5 and the finite range of Section 6). No AI tool is listed as an author.

## References

[Andrews] G. E. Andrews, *$`q`$-Catalan identities*, in: The Legacy of Alladi Ramakrishnan in the Mathematical Sciences, Springer, New York, 2010, 183–190, [doi:10.1007/978-1-4419-6263-8_10](https://doi.org/10.1007/978-1-4419-6263-8_10).

[Dhand] V. Dhand, *A combinatorial proof of strict unimodality for $`q`$-binomial coefficients*, Discrete Math. **335** (2014), 20–24, [doi:10.1016/j.disc.2014.07.001](https://doi.org/10.1016/j.disc.2014.07.001); [arXiv:1402.1199](https://arxiv.org/abs/1402.1199).

[JN] E. Y. Jin, M. E. Nebel, *New proofs of two $`q`$-analogues of Koshy’s formula*, Proc. Amer. Math. Soc. **143** (2015), no. 12, 5027–5042, [doi:10.1090/proc/12627](https://doi.org/10.1090/proc/12627); [arXiv:1309.0949](https://arxiv.org/abs/1309.0949).

[Lean] L. de Moura, S. Ullrich, *The Lean 4 theorem prover and programming language*, in: Automated Deduction – CADE 28, Lecture Notes in Comput. Sci. **12699**, Springer, 2021, 625–635, [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37).

[Mathlib] The mathlib Community, *The Lean mathematical library*, in: Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), ACM, 2020, 367–381, [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).

[OHara] K. M. O’Hara, *Unimodality of Gaussian coefficients: a constructive proof*, J. Combin. Theory Ser. A **53** (1990), 29–52, [doi:10.1016/0097-3165(90)90018-R](https://doi.org/10.1016/0097-3165(90)90018-R).

[PP1] I. Pak, G. Panova, *Strict unimodality of $`q`$-binomial coefficients*, C. R. Math. Acad. Sci. Paris **351** (2013), 415–418, [doi:10.1016/j.crma.2013.06.008](https://doi.org/10.1016/j.crma.2013.06.008); [arXiv:1306.5085](https://arxiv.org/abs/1306.5085).

[PP2] I. Pak, G. Panova, *Bounds on certain classes of Kronecker and $`q`$-binomial coefficients*, J. Combin. Theory Ser. A **147** (2017), 1–17, [doi:10.1016/j.jcta.2016.10.004](https://doi.org/10.1016/j.jcta.2016.10.004); [arXiv:1410.7087](https://arxiv.org/abs/1410.7087).

[Proctor] R. A. Proctor, *Solution of two difficult combinatorial problems with linear algebra*, Amer. Math. Monthly **89** (1982), 721–734, [doi:10.1080/00029890.1982.11995524](https://doi.org/10.1080/00029890.1982.11995524).

[Robbins] H. Robbins, *A remark on Stirling’s formula*, Amer. Math. Monthly **62** (1955), 26–29, [doi:10.2307/2308012](https://doi.org/10.2307/2308012).

[SC] *Solved conjectures in combinatorics and number theory*, repository curated by C. Davis and GPT-6.2 Astra, research note *Jin–Nebel conjecture* (“Exact reformulation of the odd case”), November 2026, <https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/jin-nebel/README.md>; see also issue #82 of the repository and <https://itsdavis.com/solved-conjectures/>. Accessed December 4, 2026.

[Stanley] R. P. Stanley, *Log-concave and unimodal sequences in algebra, combinatorics, and geometry*, Ann. New York Acad. Sci. **576** (1989), 500–535, [doi:10.1111/j.1749-6632.1989.tb16434.x](https://doi.org/10.1111/j.1749-6632.1989.tb16434.x).

[Sylvester] J. J. Sylvester, *Proof of the hitherto undemonstrated fundamental theorem of invariants*, Philos. Mag. (5) **5** (1878), 178–188, [doi:10.1080/14786447808639408](https://doi.org/10.1080/14786447808639408).

[Zanello] F. Zanello, *Zeilberger’s KOH theorem and the strict unimodality of $`q`$-binomial coefficients*, Proc. Amer. Math. Soc. **143** (2015), 2795–2799, [doi:10.1090/S0002-9939-2015-12510-5](https://doi.org/10.1090/S0002-9939-2015-12510-5); [arXiv:1311.4480](https://arxiv.org/abs/1311.4480).
