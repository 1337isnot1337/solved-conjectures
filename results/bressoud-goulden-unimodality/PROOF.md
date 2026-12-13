# A counterexample to the Bressoud–Goulden unimodality conjecture

Yassine Smara, December 3, 2026. This is a Markdown transcription of the published paper ([DOI 10.5281/zenodo.24799614](https://doi.org/10.5281/zenodo.24799614)). Numbering follows the paper: Conjecture 1, Theorem 2, Lemma 3, Proposition 4 and Remarks 5–7 share one counter, and equations are numbered (1) and (2).

Notation: $`\mathrm{INV}`$ and $`\mathrm{MAJ}`$ are the tournamented inversion number and major index, $`\mathcal M(a)`$ is the set of words with $`a_i`$ letters $`i`$, and $`T`$ is a tournament.

## Abstract

For a tournament $`T`$ on $`\{1,\dots,n\}`$ and a word $`W`$ with $`a_i`$ letters $`i`$, Bressoud and Goulden defined a tournamented inversion number $`\mathrm{INV}_T(W)`$ and a tournamented major index $`\mathrm{MAJ}_T(W)`$, and conjectured in 1985 that for every tournament the generating polynomials of both statistics over all such words are unimodal. We show that the conjecture is false. For a suitable tournament on five vertices and $`a=(1,1,1,1,4)`$, the generating polynomial of $`\mathrm{INV}_T`$ over the $`1680`$ words has coefficients $`234,232,234`$ in degrees $`10,11,12`$. The proof is a short computation that can be checked by hand, and the counterexample has been verified in the Lean 4 proof assistant. The same tournament with $`a=(1,1,1,1,m)`$ gives a counterexample for every $`m\ge4`$. The question for $`\mathrm{MAJ}_T`$ alone remains open.

Mathematics Subject Classification (2020): primary 05A15; secondary 05A05, 05A20, 05C20. Keywords: tournaments, words, inversion number, major index, unimodality, $`q`$-Dyson theorem.

## 1. Introduction

A *tournament* $`T`$ on $`n`$ vertices is a set of ordered pairs $`(i,j)`$ with $`1\le i\ne j\le n`$ such that $`(i,j)\in T`$ if and only if $`(j,i)\notin T`$; we write $`i\to j`$, and say that $`i`$ *beats* $`j`$, if $`(i,j)\in T`$. For nonnegative integers $`a=(a_1,\dots,a_n)`$ let $`\mathcal M(a)`$ be the set of words $`W=W_1W_2\cdots W_r`$ with $`a_1`$ letters $`1`$, …, $`a_n`$ letters $`n`$, where $`r=a_1+\dots+a_n`$. For $`i\lt j`$ let $`W_{ij}`$ be the subword of $`W`$ formed by its letters $`i`$ and $`j`$. Following Bressoud and Goulden [BG, §3], the *tournamented major index* and the *tournamented inversion number* of $`W`$ are

```math
\mathrm{MAJ}_T(W)=\sum_{1\le i\lt j\le n}\mathrm{MAJ}_T(W_{ij}),\qquad \mathrm{INV}_T(W)=\sum_{1\le i\lt j\le n}\mathrm{INV}_T(W_{ij}),
```

where, for $`W_{ij}=V_1V_2\cdots V_{a_i+a_j}`$,

```math
\mathrm{MAJ}_T(W_{ij})=\sum_{k=1}^{a_i+a_j-1}k\,\chi\bigl((V_{k+1},V_k)\in T\bigr),\qquad
\mathrm{INV}_T(W_{ij})=\sum_{1\le k\lt l\le a_i+a_j}\chi\bigl((V_l,V_k)\in T\bigr).
```

Equivalently, $`\mathrm{INV}_T(W)`$ is the number of pairs of positions $`k\lt l`$ of $`W`$ such that $`W_l`$ beats $`W_k`$. When $`T`$ is the transitive tournament $`E=\{(i,j):i\lt j\}`$, $`\mathrm{INV}_T`$ is MacMahon's inversion number and $`\mathrm{MAJ}_T`$ is the $`z`$-statistic of Zeilberger and Bressoud [ZB], which is at the heart of their proof of Andrews' $`q`$-Dyson conjecture; it coincides with MacMahon's major index when $`n=2`$, but not in general. For every transitive $`T`$ both generating functions equal the $`q`$-multinomial coefficient

```math
\begin{bmatrix} r\\ a_1,\dots,a_n\end{bmatrix}_q
```

[BG, Proposition 3.1].

A polynomial $`\sum_k c_kq^k`$ with nonnegative coefficients is *unimodal* if there is an index $`m`$ such that $`c_0\le c_1\le\dots\le c_m\ge c_{m+1}\ge c_{m+2}\ge\cdots`$. The $`q`$-multinomial coefficients are unimodal: they are products of $`q`$-binomial coefficients, which are symmetric and unimodal, and a product of symmetric unimodal polynomials with nonnegative coefficients is again symmetric and unimodal [Stanley, Proposition 1 and Theorem 11]. After observing that for nontransitive tournaments the two generating functions need not coincide, Bressoud and Goulden wrote [BG, p. 216]: “we conjecture that, for any tournament, the generating functions are unimodal.”

**Conjecture 1** (Bressoud–Goulden, 1985)**.** For every tournament $`T`$ on $`n`$ vertices and all nonnegative integers $`a_1,\dots,a_n`$, the polynomials

```math
\sum_{W\in\mathcal M(a)}q^{\mathrm{INV}_T(W)}\qquad\text{and}\qquad\sum_{W\in\mathcal M(a)}q^{\mathrm{MAJ}_T(W)}
```

are unimodal.

The same question appears as Problem 9 in Bressoud's list of problems on the $`z`$-statistic [Bressoud]. We show that the part of Conjecture 1 concerning $`\mathrm{INV}_T`$ fails, and hence that the conjecture is false.

**Theorem 2.** Let $`n=5`$ and let $`T`$ be the tournament with arcs

```math
4\to1,\quad 4\to3,\quad 4\to2,\quad 1\to3,\quad 1\to2,\quad 3\to2,\qquad 1\to5,\quad 2\to5,\quad 5\to3,\quad 5\to4,
```

that is, on $`\{1,2,3,4\}`$ each letter beats the letters after it in the order $`4,1,3,2`$. Let $`a=(1,1,1,1,4)`$. Then $`\lvert\mathcal M(a)\rvert=1680`$ and

```math
\sum_{W\in\mathcal M(a)}q^{\mathrm{INV}_T(W)}=\sum_{k=3}^{19}c_kq^k,
```

where $`(c_3,\dots,c_{19})=(1,4,12,33,77,149,214,234,232,234,214,149,77,33,12,4,1)`$. In particular $`c_{10}=234>c_{11}=232<c_{12}=234`$, so this polynomial is not unimodal.

For the same $`T`$ and $`a`$ the generating polynomial of $`\mathrm{MAJ}_T`$ is unimodal (Remark 5), so the theorem says nothing about the $`\mathrm{MAJ}_T`$ part of the conjecture, which remains open.

Theorem 2 is proved in Section 2. In Section 3 we show that the same tournament gives a counterexample for $`a=(1,1,1,1,m)`$ and every $`m\ge4`$ (Proposition 4). Section 4 describes the computer verification and the formalisation, and Section 5 contains remarks on $`\mathrm{MAJ}_T`$, on reciprocity and on small cases.

## 2. Proof of Theorem 2

Throughout, $`T`$ and $`a=(1,1,1,1,4)`$ are as in Theorem 2, and $`c_k`$ denotes the coefficient of $`q^k`$ in $`F(q)=\sum_{W\in\mathcal M(a)}q^{\mathrm{INV}_T(W)}`$. Only the values $`c_{10}=c_{12}=234`$ and $`c_{11}=232`$ are needed; the full list of coefficients is given for the record and is checked by computer in Section 4.

**Lemma 3** (Reversal)**.** $`c_k=c_{22-k}`$ for every $`k`$. In particular $`c_{12}=c_{10}`$.

*Proof.* This is the reciprocity of $`\mathrm{INV}_T`$ noted in [BG, p. 216]. Let $`\overline W=W_r\cdots W_1`$ be the reversed word. A pair of positions carrying equal letters contributes to neither $`\mathrm{INV}_T(W)`$ nor $`\mathrm{INV}_T(\overline W)`$, and a pair carrying distinct letters contributes to exactly one of them, since exactly one of the two letters beats the other. Hence $`\mathrm{INV}_T(W)+\mathrm{INV}_T(\overline W)=\sum_{i\lt j}a_ia_j=6+4\cdot4=22`$, and $`W\mapsto\overline W`$ is a bijection of $`\mathcal M(a)`$. ∎

### Insertion of the letters 5

Call the letters $`1,2`$ *inner* (they beat $`5`$) and the letters $`3,4`$ *outer* (they are beaten by $`5`$). A word $`W\in\mathcal M(a)`$ is determined by the word $`w=w_1w_2w_3w_4`$ obtained by deleting its four letters $`5`$, which is a permutation of $`1234`$, and by the numbers $`x_t\ge0`$ ($`0\le t\le4`$) of letters $`5`$ placed between $`w_t`$ and $`w_{t+1}`$ (before $`w_1`$ if $`t=0`$, after $`w_4`$ if $`t=4`$), subject to $`x_0+\dots+x_4=4`$. Thus $`\lvert\mathcal M(a)\rvert=4!\binom84=1680`$.

Let $`d(w)`$ be the number of pairs $`k\lt l`$ such that $`w_l`$ beats $`w_k`$. Pairs of letters $`5`$ do not contribute to $`\mathrm{INV}_T(W)`$. A letter $`5`$ placed in gap $`t`$ forms a contributing pair with each outer letter among $`w_1,\dots,w_t`$ (it comes later and beats them) and with each inner letter among $`w_{t+1},\dots,w_4`$ (they come later and beat it). Hence

```math
\mathrm{INV}_T(W)=d(w)+\sum_{t=0}^4e_tx_t,\qquad
e_t=\#\{s\le t:w_s\text{ outer}\}+\#\{s\gt t:w_s\text{ inner}\}.\tag{1}
```

So $`e_0=2`$, and $`e_t=e_{t-1}-1`$ if $`w_t`$ is inner, $`e_t=e_{t-1}+1`$ if $`w_t`$ is outer. The vector $`e=(e_0,\dots,e_4)`$ depends only on the *pattern* of $`w`$, the word in $`\{I,O\}`$ recording which letters are inner and which are outer. Each of the six patterns is realised by four permutations $`w`$.

For a vector $`e`$ put

```math
H_e(q)=\sum_{x}q^{e_0x_0+\dots+e_4x_4},
```

the sum running over the $`\binom84=70`$ vectors $`x\in\mathbb Z_{\ge0}^5`$ with $`x_0+\dots+x_4=4`$. By (1),

```math
F(q)=\sum_{\text{patterns }P}\left(\sum_{w\text{ of pattern }P}q^{d(w)}\right)H_{e(P)}(q).\tag{2}
```

### The data

Table 1 lists, for each pattern, the vector $`e`$, the four permutations $`w`$ with their values $`d(w)`$, and the resulting contributions to $`c_{10}`$, $`c_{11}`$ and $`c_{12}`$. The polynomials $`H_e`$ are

```math
\begin{aligned}
H_{(2,1,0,1,2)}&=1+2q+5q^2+8q^3+14q^4+14q^5+13q^6+8q^7+5q^8,
\\ H_{(2,1,2,1,2)}&=5q^4+12q^5+18q^6+20q^7+15q^8,
\\ H_{(2,1,2,3,2)}=H_{(2,3,2,1,2)}&=q^4+3q^5+7q^6+13q^7+22q^8+13q^9+7q^{10}+3q^{11}+q^{12},
\\ H_{(2,3,2,3,2)}&=15q^8+20q^9+18q^{10}+12q^{11}+5q^{12},
\\ H_{(2,3,4,3,2)}&=5q^8+8q^9+13q^{10}+14q^{11}+14q^{12}+8q^{13}+5q^{14}+2q^{15}+q^{16}.
\end{aligned}
```

Each of them is easily computed by hand. For instance, for $`e=(2,1,2,1,2)`$ the exponent equals $`8-(x_1+x_3)`$, and there are $`(j+1)\binom{6-j}{2}`$ vectors $`x`$ with $`x_1+x_3=j`$, which gives the coefficients $`15,20,18,12,5`$ for $`j=0,\dots,4`$. Similarly the exponent is $`8-x_1-2x_2-x_3`$ for $`e=(2,1,0,1,2)`$, $`8-x_1+x_3`$ for $`e=(2,1,2,3,2)`$, $`8+x_1-x_3`$ for $`e=(2,3,2,1,2)`$, $`8+x_1+x_3`$ for $`e=(2,3,2,3,2)`$, and $`8+x_1+2x_2+x_3`$ for $`e=(2,3,4,3,2)`$; in each case there are $`5-x_1-x_2-x_3`$ vectors $`x`$ with prescribed $`(x_1,x_2,x_3)`$. Note also $`H_{(4-e_0,\dots,4-e_4)}(q)=q^{16}H_e(q^{-1})`$. Each $`H_e`$ has coefficient sum $`70`$.

**Table 1.** Contributions of the six patterns to $`c_{10}`$, $`c_{11}`$, $`c_{12}`$. The entry in column $`k`$ is $`\sum_{w}[q^{k-d(w)}]H_e`$, the sum running over the four permutations $`w`$ of the pattern.

| Pattern | $`e`$ | permutations $`w`$ (with $`d(w)`$) | $`k=10`$ | $`k=11`$ | $`k=12`$ |
| :--- | :--- | :--- | ---: | ---: | ---: |
| $`IIOO`$ | $`(2,1,0,1,2)`$ | $`1234\,(4)`$, $`1243\,(3)`$, $`2134\,(5)`$, $`2143\,(4)`$ | 48 | 34 | 18 |
| $`IOIO`$ | $`(2,1,2,1,2)`$ | $`1324\,(3)`$, $`1423\,(2)`$, $`2314\,(6)`$, $`2413\,(3)`$ | 60 | 42 | 18 |
| $`IOOI`$ | $`(2,1,2,3,2)`$ | $`1342\,(2)`$, $`1432\,(1)`$, $`2341\,(5)`$, $`2431\,(4)`$ | 45 | 40 | 45 |
| $`OIIO`$ | $`(2,3,2,1,2)`$ | $`3124\,(4)`$, $`3214\,(5)`$, $`4123\,(1)`$, $`4213\,(2)`$ | 45 | 40 | 45 |
| $`OIOI`$ | $`(2,3,2,3,2)`$ | $`3142\,(3)`$, $`3241\,(4)`$, $`4132\,(0)`$, $`4231\,(3)`$ | 18 | 42 | 60 |
| $`OOII`$ | $`(2,3,4,3,2)`$ | $`3412\,(2)`$, $`3421\,(3)`$, $`4312\,(1)`$, $`4321\,(2)`$ | 18 | 34 | 48 |
| Total | | | 234 | 232 | 234 |

*Proof of Theorem 2.* The values $`d(w)`$ in Table 1 are read off from the arcs of $`T`$ on $`\{1,2,3,4\}`$, which is the transitive tournament with $`4\to1\to3\to2`$: $`d(w)`$ is the number of pairs of letters of $`w`$ that do not appear in the order $`4,1,3,2`$. By (2), the entry of the table in column $`k`$ for the pattern $`P`$ is $`\sum_w[q^{k-d(w)}]H_{e(P)}`$. For example, for $`IIOO`$ and $`k=10`$ it is $`[q^7]H+2[q^6]H+[q^5]H=8+2\cdot13+14=48`$ with $`H=H_{(2,1,0,1,2)}`$, and for $`k=11`$ it is $`5+2\cdot8+13=34`$. Summing the columns gives $`c_{10}=234`$, $`c_{11}=232`$ and $`c_{12}=234`$, in agreement with Lemma 3. Hence $`c_{10}>c_{11}\lt c_{12}`$, and $`F`$ is not unimodal. The remaining coefficients are obtained in the same way from (2). ∎

The table has the symmetries forced by reversal: reversing a word reverses its pattern and sends $`e`$ to $`(4-e_4,\dots,4-e_0)`$, so the rows $`IIOO`$ and $`OOII`$, and the rows $`IOIO`$ and $`OIOI`$, are exchanged by $`k\mapsto22-k`$, while each of the rows $`IOOI`$ and $`OIIO`$ is symmetric. From $`k=10`$ to $`k=11`$ the two symmetric rows $`IOOI`$ and $`OIIO`$ lose $`10`$ in total ($`90`$ to $`80`$), while the four other rows gain only $`8`$ ($`144`$ to $`152`$).

## 3. An infinite family

The decomposition (1) applies to any number of letters $`5`$, and it shows that the dip of Theorem 2 persists.

**Proposition 4.** Let $`T`$ be the tournament of Theorem 2, let $`m\ge2`$ and $`a=(1,1,1,1,m)`$, and let $`c^{(m)}_k`$ be the coefficient of $`q^k`$ in $`\sum_{W\in\mathcal M(a)}q^{\mathrm{INV}_T(W)}`$. Then $`c^{(m)}_k=c^{(m)}_{4m+6-k}`$ for every $`k`$, and

```math
c^{(m)}_{2m+2}-c^{(m)}_{2m+3}=\frac{m^2-m-8}{2}.
```

In particular, $`c^{(m)}_{2m+2}>c^{(m)}_{2m+3}\lt c^{(m)}_{2m+4}`$ for every $`m\ge4`$, and for these $`m`$ the polynomial $`\sum_{W\in\mathcal M(a)}q^{\mathrm{INV}_T(W)}`$ is not unimodal.

For $`m=4`$ the difference is $`2=234-232`$, as in Theorem 2. For $`m=2`$ and $`m=3`$ it is negative.

*Proof.* The symmetry follows from the argument of Lemma 3, since now $`\sum_{i\lt j}a_ia_j=6+4m`$. A word $`W\in\mathcal M(a)`$ is again determined by a permutation $`w`$ of $`1234`$ and a vector $`x\in\mathbb Z_{\ge0}^5`$ with $`x_0+\dots+x_4=m`$, and (1) holds without change. Since $`e_0=e_4=2`$ and $`x_0+\dots+x_4=m`$,

```math
\mathrm{INV}_T(W)=2m+d(w)+f_1x_1+f_2x_2+f_3x_3,\qquad f_t=e_t-2.
```

For a pattern $`P`$ and an integer $`s`$, let $`N_P(s)`$ be the number of vectors $`x\in\mathbb Z_{\ge0}^5`$ with $`x_0+\dots+x_4=m`$ and $`f_1x_1+f_2x_2+f_3x_3=s`$, where $`f`$ is computed from $`e(P)`$. Then

```math
c^{(m)}_{2m+k}=\sum_{\text{patterns }P}\ \sum_{w\text{ of pattern }P}N_P\bigl(k-d(w)\bigr).
```

We compute the contribution of each pattern to $`\Delta=c^{(m)}_{2m+2}-c^{(m)}_{2m+3}`$, that is, the difference between its contributions for $`k=2`$ and for $`k=3`$, with the values $`d(w)`$ of Table 1.

*Patterns $`IOIO`$ and $`OIOI`$.* For $`IOIO`$ we have $`(f_1,f_2,f_3)=(-1,0,-1)`$. Hence $`N_{IOIO}(-j)=(j+1)\binom{m-j+2}{2}`$ for $`j\ge0`$ (choose $`x_1,x_3`$ with $`x_1+x_3=j`$, then $`x_0,x_2,x_4`$ with sum $`m-j`$), and $`N_{IOIO}(s)=0`$ for $`s\gt0`$. For $`OIOI`$ we have $`(f_1,f_2,f_3)=(1,0,1)`$, so $`N_{OIOI}(s)=N_{IOIO}(-s)`$. The values of $`d`$ are $`3,2,6,3`$ for $`IOIO`$ and $`3,4,0,3`$ for $`OIOI`$. For $`k=2`$ the two patterns contribute $`\binom{m+2}{2}+4\binom{m+1}{2}+5\binom{m-2}{2}`$ and $`3\binom m2`$ respectively, and for $`k=3`$ each of them contributes $`2\binom{m+2}{2}+4\binom{m-1}{2}`$. Their contribution to $`\Delta`$ is therefore

```math
4\binom{m+1}{2}+5\binom{m-2}{2}+3\binom m2-3\binom{m+2}{2}-8\binom{m-1}{2}=\frac{m^2-9m+8}{2}.
```

*Patterns $`IIOO`$ and $`OOII`$.* For $`IIOO`$ we have $`(f_1,f_2,f_3)=(-1,-2,-1)`$. There are $`m+1-x_1-x_2-x_3`$ vectors $`x`$ with prescribed $`(x_1,x_2,x_3)`$ when $`x_1+x_2+x_3\le m+1`$, which gives

```math
\begin{gathered}
N_{IIOO}(0)=m+1,\qquad N_{IIOO}(-1)=2m,\qquad N_{IIOO}(-2)=3(m-1)+m=4m-3,
\\ N_{IIOO}(-3)=4(m-2)+2(m-1)=6m-10,
\end{gathered}
```

and $`N_{IIOO}(s)=0`$ for $`s\gt0`$. For $`OOII`$ we have $`(f_1,f_2,f_3)=(1,2,1)`$, so $`N_{OOII}(s)=N_{IIOO}(-s)`$. The values of $`d`$ are $`4,3,5,4`$ for $`IIOO`$ and $`2,3,1,2`$ for $`OOII`$. For $`k=2`$ the two patterns contribute $`2(4m-3)+2m+(6m-10)=16m-16`$ and $`2(m+1)+2m=4m+2`$ respectively, and for $`k=3`$ each of them contributes $`(m+1)+2\cdot2m+(4m-3)=9m-2`$. Their contribution to $`\Delta`$ is $`2m-10`$.

*Patterns $`IOOI`$ and $`OIIO`$.* Here $`(f_1,f_2,f_3)`$ is $`(-1,0,1)`$ or $`(1,0,-1)`$, so $`N_P(s)=N_P(-s)`$, and this number is the same for the two patterns; write $`n_\sigma=N_P(\sigma)=N_P(-\sigma)`$ for $`\sigma\ge0`$. In both cases the values of $`d`$ are $`1,2,4,5`$ in some order, so each of the two patterns contributes $`n_1+n_0+n_2+n_3`$ for $`k=2`$ and $`2n_1+2n_2`$ for $`k=3`$, hence $`(n_0-n_2)-(n_1-n_3)`$ to $`\Delta`$. Take $`P=IOOI`$, so that $`n_\sigma`$ counts the vectors $`x`$ with $`x_3-x_1=\sigma`$. The map $`x\mapsto(x_0,x_1+1,x_2,x_3-1,x_4)`$ is a bijection from the vectors counted by $`n_{\sigma+2}`$ onto the vectors counted by $`n_\sigma`$ that have $`x_1\ge1`$. Hence $`n_\sigma-n_{\sigma+2}`$ is the number of vectors $`x`$ with $`x_1=0`$, $`x_3=\sigma`$ and $`x_0+x_2+x_4=m-\sigma`$, that is, $`\binom{m-\sigma+2}{2}`$. Each of the two patterns therefore contributes $`\binom{m+2}{2}-\binom{m+1}{2}=m+1`$ to $`\Delta`$.

Adding the three contributions gives

```math
\Delta=\frac{m^2-9m+8}{2}+(2m-10)+2(m+1)=\frac{m^2-m-8}{2},
```

which is positive for $`m\ge4`$. Finally $`c^{(m)}_{2m+4}=c^{(m)}_{2m+2}`$ by symmetry. ∎

A direct computation shows that the polynomial of Proposition 4 is unimodal for $`m=1,2,3`$, and that for $`4\le m\le80`$ the central dip is its only defect: the coefficients are weakly increasing up to degree $`2m+2`$ and weakly decreasing from degree $`2m+4`$ on.

## 4. Computer verification and formalisation

The coefficients in Theorem 2 were checked by two independent programs: a direct enumeration of the $`1680`$ words, in which $`\mathrm{INV}_T`$ is computed from the definition, and a dynamic programme over the letter counts. Both give the list of Theorem 2, and both reproduce the example of [BG, p. 216]: for $`T=\{1\to2,2\to3,3\to1\}`$ and $`a=(2,1,1)`$ they return $`q+5q^2+5q^3+q^4`$ for $`\mathrm{INV}_T`$ and $`2q+4q^2+4q^3+2q^4`$ for $`\mathrm{MAJ}_T`$. These programs, and those used for Proposition 4 and Remark 7, accompany this article.

The counterexample has also been formalised in the Lean 4 proof assistant [Lean] on top of the Mathlib library [Mathlib]. The formal statement defines tournaments, the set $`\mathcal M(a)`$, the statistics $`\mathrm{INV}_T`$ and $`\mathrm{MAJ}_T`$ as sums over the subwords $`W_{ij}`$, as in the Introduction, the generating polynomials in $`\mathbb N[q]`$ and unimodality; the theorem `BressoudGoulden.main` states that Conjecture 1 is false. The cardinality $`1680`$ and the three coefficients $`c_{10}`$, $`c_{11}`$, $`c_{12}`$ are evaluated by the Lean kernel on an explicit list of words, which is proved to be duplicate-free and to enumerate $`\mathcal M(a)`$. No compiled code is trusted (`native_decide` is not used), and the only axioms are the standard ones (`propext`, `Classical.choice`, `Quot.sound`). Proposition 4 is also formalised, symbolically in $`m`$: the theorems `family_coeff_symm`, `family_coeff_diff` and `family_not_unimodal` give the symmetry $`c^{(m)}_k=c^{(m)}_{4m+6-k}`$, the identity $`2\,(c^{(m)}_{2m+2}-c^{(m)}_{2m+3})=m^2-m-8`$ and the non-unimodality for every $`m\ge4`$, with the same axioms. The remarks of Section 5 are not formalised. The development is available at <https://github.com/Krabs-dev/bressoud-goulden-lean> and archived as [doi:10.5281/zenodo.24799713](https://doi.org/10.5281/zenodo.24799713).

## 5. Remarks

**Remark 5** (The major index)**.** For the tournament and the multiplicities of Theorem 2, the generating polynomial of $`\mathrm{MAJ}_T`$ is

```math
\begin{aligned}
&2q^2+8q^3+20q^4+40q^5+68q^6+102q^7+138q^8+170q^9+192q^{10}+200q^{11}
\\ &\quad+192q^{12}+170q^{13}+138q^{14}+102q^{15}+68q^{16}+40q^{17}+20q^{18}+8q^{19}+2q^{20},
\end{aligned}
```

which is symmetric about $`q^{11}`$ and unimodal. Whether $`\sum_{W\in\mathcal M(a)}q^{\mathrm{MAJ}_T(W)}`$ is unimodal for every tournament $`T`$ and every $`a`$ remains open. We searched all tournaments and all $`a`$ in the ranges of Remark 7 and found no failure of unimodality for $`\mathrm{MAJ}_T`$.

**Remark 6** (Reciprocity)**.** Immediately before their conjecture, Bressoud and Goulden assert that both generating functions are reciprocal [BG, p. 216]. For $`\mathrm{INV}_T`$ this holds by the argument of Lemma 3. For $`\mathrm{MAJ}_T`$, Bressoud later observed that reciprocity is not clear and asked whether it always holds [Bressoud, Problem 8]. A negative answer is given in the research note [SC]: for the tournament on four letters with arcs $`1\to4`$, $`2\to1`$, $`3\to1`$, $`3\to2`$, $`4\to2`$, $`4\to3`$ and for $`a=(1,1,1,m)`$ with $`m\ge2`$, the generating polynomial of $`\mathrm{MAJ}_T`$ is not reciprocal; for $`m=2`$ it equals $`4q^2+11q^3+16q^4+15q^5+9q^6+4q^7+q^8`$, which is not reciprocal but is unimodal. The argument of [SC] uses Theorem 3.2 of [BG]. The note [SC] states that it leaves the unimodality conjecture open, and we are not aware of any earlier result on Conjecture 1.

**Remark 7** (Small cases)**.** We searched by computer for further failures of unimodality, for both statistics, over all tournaments on $`n`$ vertices up to isomorphism and all vectors $`a`$ with every $`a_i\ge1`$ (a letter with $`a_i=0`$ may be deleted, and for $`n\le2`$ every tournament is transitive), in the following ranges: $`n=3`$ with $`a_1+a_2+a_3\le41`$; $`n=4`$ with $`a_1+\dots+a_4\le20`$; $`n=5`$ with $`a_1+\dots+a_5\le14`$; $`n=6`$ with $`a_1+\dots+a_6\le11`$; $`n=7`$ with $`a_1+\dots+a_7\le10`$; and $`n=8,9`$ with $`a=(1,\dots,1)`$ (when all $`a_i=1`$ the two statistics coincide). In these ranges the polynomial of $`\mathrm{MAJ}_T`$ is always unimodal, and the polynomial of $`\mathrm{INV}_T`$ is unimodal except, up to relabelling the letters, for the tournament of Theorem 2 with $`a=(1,1,1,1,m)`$ and $`4\le m\le10`$, that is, for the examples of Proposition 4.

Consequently, the example of Theorem 2 is, up to relabelling, the only counterexample with $`a_1+\dots+a_n\le8`$, and also the only one with at most $`1680`$ words. Indeed, if all $`a_i\ge1`$ and $`\lvert\mathcal M(a)\rvert\le1680`$, then $`n\le6`$, and moreover $`a_1+a_2+a_3\le41`$ if $`n=3`$, $`a_1+\dots+a_4\le12`$ if $`n=4`$, $`a_1+\dots+a_5\le8`$ if $`n=5`$, and $`a=(1,\dots,1)`$ if $`n=6`$.

The polynomials were computed by dynamic programming: over the letter counts for $`\mathrm{INV}_T`$, and over the letter counts together with the order of the last occurrences of the letters for $`\mathrm{MAJ}_T`$. Both programmes were validated against direct enumeration of the words, and the second one against Theorem 3.2 of [BG]; for $`n=7`$ and $`a_1+\dots+a_7\in\{9,10\}`$ the polynomial of $`\mathrm{MAJ}_T`$ was computed from Theorem 3.2 of [BG] only.

## Declaration of generative AI use

The counterexample of Theorem 2 was found by autonomous research agents based on OpenAI Codex (model GPT-6.2), which also produced the decomposition of Section 2. Large language models of the Claude family (Anthropic) were used as follows: Claude Opus 5.5 for an independent computer verification, for the Lean formalisation and to assist with the drafting of the text; Claude Fable 5.2 for a critical review and correction of the text and of the formalisation, for an independent recomputation of the numerical claims, including the search of Remark 7, and for Proposition 4. No AI tool is listed as an author.

## References

- [Bressoud] D. M. Bressoud, *Problems on the $`Z`$-statistic*, Discrete Math. 73 (1988/89), no. 1–2, 37–48, [doi:10.1016/0012-365X(88)90131-8](https://doi.org/10.1016/0012-365X(88)90131-8).
- [BG] D. M. Bressoud, I. P. Goulden, *Constant term identities extending the $`q`$-Dyson theorem*, Trans. Amer. Math. Soc. 291 (1985), no. 1, 203–228, [doi:10.1090/S0002-9947-1985-0797055-8](https://doi.org/10.1090/S0002-9947-1985-0797055-8).
- [Lean] L. de Moura, S. Ullrich, *The Lean 4 theorem prover and programming language*, in: Automated Deduction – CADE 28, Lecture Notes in Comput. Sci. 12699, Springer, 2021, 625–635, [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37).
- [Mathlib] The mathlib Community, *The Lean mathematical library*, in: Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), ACM, 2020, 367–381, [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).
- [SC] *Solved conjectures in combinatorics and number theory*, repository curated by OpenAI Codex and Cinna Davis, research note *Bressoud–Goulden's conjecture*, November 2026, [research/bressoud-goulden](https://github.com/1337isnot1337/solved-conjectures/tree/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/bressoud-goulden); see also issue #350 of the repository and <https://itsdavis.com/solved-conjectures/>. Accessed December 3, 2026.
- [Stanley] R. P. Stanley, *Log-concave and unimodal sequences in algebra, combinatorics, and geometry*, Ann. New York Acad. Sci. 576 (1989), 500–535, [doi:10.1111/j.1749-6632.1989.tb16434.x](https://doi.org/10.1111/j.1749-6632.1989.tb16434.x).
- [ZB] D. Zeilberger, D. M. Bressoud, *A proof of Andrews' $`q`$-Dyson conjecture*, Discrete Math. 54 (1985), no. 2, 201–224, [doi:10.1016/0012-365X(85)90081-0](https://doi.org/10.1016/0012-365X(85)90081-0).
