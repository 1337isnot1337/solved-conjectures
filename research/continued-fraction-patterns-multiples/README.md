# Recurrent continued fraction patterns in integer multiples

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3177)

**Candidate theorem.** Let $`\alpha`$ be a badly approximable real number. For every nonempty finite word $`w`$ of positive integers and every positive integer $`M`$, there is a positive multiple $`n`$ of $`M`$ such that $`w`$ occurs infinitely often in the simple continued fraction of $`n\alpha`$.

Here badly approximable means $`\inf_{q\ge1} q\|q\alpha\|_{\mathbb Z}>0`$, with the infimum over integers and the norm denoting distance to the nearest integer. Taking $`M=1`$ gives [Einsiedler, Fishman and Shapira, Question 5.7](https://people.math.ethz.ch/~einsiedl/EFS6.pdf#page=17). Arbitrarily large multipliers give [Bugeaud, Problem 10.55, p. 222](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=240).

We use [Einsiedler, Fishman and Shapira, Theorem 1.11](https://arxiv.org/pdf/0908.2350#page=5). For every irrational $`x`$, if $`a_i`$ denotes the $`i`$-th partial quotient after the integer part, then

```math
 \sup_{m\ge1}\limsup_{i\to\infty}a_i(mx)=\infty .
 \tag{1}
```

We use no entropy hypothesis. For the stronger frequency conclusions available with such a hypothesis see [Aka and Gonen Cohen, Theorem 1.10 and Corollary 1.11](https://arxiv.org/pdf/2611.15558v2#page=6).

**Idea.** A missing word excludes an open set of lattice bases. By (1) there are arbitrarily long excursions into the cusp among the different multiples. Near an end of such an excursion we obtain a limiting lattice with a horizontal vector. We retain the integral changes of basis modulo every integer. At a horizontal vector these data let us divide a real number coherently on the circle. Avoiding an interval forces all the divisions to come from ordinary real division. This pins down both the real basis and the congruences. Taking a suitable power of two then magnifies one small deviation from the forced form and yields a contradiction.

It suffices to prove the claim for $`M=1`$, because $`M\alpha`$ is badly approximable. Indeed

```math
 q\|qM\alpha\|_{\mathbb Z}\ge
 \frac1M\inf_{k\ge1} k\|k\alpha\|_{\mathbb Z}.
```

Suppose then that for some $`\alpha,w`$ no positive multiple contains $`w`$ infinitely often.

## 1. An open set and the limits to be used

Write
```math
 U(x)=\begin{pmatrix}1&x\\0&1\end{pmatrix},
 \qquad a_t=\mathop{\mathrm{diag}}(e^t,e^{-t}),
 \qquad G=\{g\in\mathrm{GL}_2(\mathbb R):|\det g|=1\},
 \qquad \Gamma=\mathrm{GL}_2(\mathbb Z).
```

Choose a nonempty bounded open interval $`I\subset(1,\infty)`$ inside the continued fraction cylinder for $`w`$, with the initial integer part included in the word. Thus every irrational $`z\in I`$ begins with $`w`$. For instance take a smaller interval in the image of $`(1,\infty)`$ under $`z\mapsto[w_1;\ldots,w_k,z]`$.

Let $`V`$ be the set of matrices in $`G`$ whose column lattice has a basis with columns $`(X_1,Y_1)^{\mathsf T},(X_2,Y_2)^{\mathsf T}`$ satisfying

```math
 0\lt Y_1\lt Y_2,\qquad X_2\ne0,\qquad -X_1/X_2\in I .
 \tag{2}
```

This is an open, right-$`\Gamma`$-invariant set. It is nonempty by taking columns $`(z,1)^{\mathsf T},(-1,2)^{\mathsf T}`$ for $`z\in I`$ and scaling to determinant one.

Fix $`\beta=n\alpha`$, with $`n\ge1`$ fixed for now. No limit as $`t_i\to+\infty`$ of matrices

```math
 a_{t_i} U(-\beta) L_i,\qquad L_i\in\Gamma,
 \tag{3}
```

belongs to $`V`$. Indeed if a limit belongs to $`V`$, apply the same right change of integral basis to all the matrices so their own columns tend to a pair satisfying (2). Denote the columns of the resulting integral matrices by $`(p_1,q_1)^{\mathsf T},(p_2,q_2)^{\mathsf T}`$, suppressing the index $`i`$. For large $`i`$ we have $`0\lt q_1\lt q_2`$ and $`q_2\to\infty`$. Also

```math
 z=-\frac{p_1-\beta q_1}{p_2-\beta q_2}\in I,\qquad
 \beta=\frac{p_1+z p_2}{q_1+z q_2}.
```

The two reduced fractions are consecutive convergents of $`\beta`$ followed by complete quotient $`z`$. To see this, use the two finite expansions of $`p_2/q_2`$, allowing a final 1. Their penultimate convergents are the two fractions with positive smaller denominator having determinant $`\pm1`$ with $`p_2/q_2`$, one of each sign. Indeed their determinants have opposite signs, and each sign determines the smaller positive denominator uniquely modulo $`q_2`$. Choose the expansion with penultimate fraction $`p_1/q_1`$ and append the complete quotient $`z>1`$, which is irrational since $`\beta`$ is irrational. Thus $`w`$ occurs after convergents of unbounded denominator, a contradiction.

Record along with a limit $`g`$ in (3) a simultaneous limit $`C`$ of the matrices $`L_i`$ modulo every positive integer. We call $`(g,C)`$ a **pair for** $`n`$. Existence of this extra limit on a subsequence follows by diagonal extraction from the finite residue sets. Equivalently $`C=(C_p)_p`$ with $`C_p\in\mathrm{GL}_2(\mathbb Z_p)`$ for each prime $`p`$. We use the $`p`$-adic integers simply as compatible systems of residues modulo all powers of $`p`$. A unit is a residue system nonzero modulo $`p`$. Division by $`p^h`$ on systems divisible by $`p^h`$ is determined modulo $`p^k`$ using the original system modulo $`p^{h+k}`$.

For each pair for a fixed $`n`$, both coordinates of $`gv`$ are nonzero for every nonzero $`v\in\mathbb Z^2`$. In fact if $`L_i v=(p_i,q_i)^{\mathsf T}`$, then $`q_i=0`$ is impossible for large $`i`$ because the first coordinate of (3) applied to $`v`$ would be unbounded. The absolute product of the two coordinates equals $`|q_i(p_i-\beta q_i)|`$, which is bounded away from zero because $`\beta`$ is badly approximable.

Now let $`Z`$ be the set of all limits of pairs for varying $`n_j`$ such that

```math
 \text{every positive integer divides }n_j
       \text{ for all sufficiently large }j .
 \tag{4}
```

Convergence is real in the first matrix and modulo every fixed integer in the second. The real matrix of every element of $`Z`$ is still outside $`V`$ by openness. It can now have a zero entry. The distinction between the two stages of limits is essential.

## 2. Changing the multiplier

For both the individual pairs and the limiting set we have two immediate operations. We may multiply $`g`$ on the left by any $`a_t`$, leaving $`C`$ unchanged. We may also multiply both matrices on the right by the same element of $`\Gamma`$.

Here is the rule that changes the multiplier. Take coprime positive integers $`A,B`$ and put $`D=\mathop{\mathrm{diag}}(B,A)`$. For a pair for $`n`$ assume $`B\mid n`$. Let $`R`$ have as columns any integral basis of

```math
 \left\{v\in\mathbb Z^2:
  (Cv)_1\equiv0\pmod B,\quad (Cv)_2\equiv0\pmod A\right\}.
 \tag{5}
```

Then a pair for $`nA/B`$ is

```math
 \left(D^{-1}gR,\ D^{-1}CR\right).
 \tag{6}
```

Indeed for all large $`i`$ the congruences in (5) are those determined by $`L_i`$. The matrix $`L_i`$ sends that sublattice bijectively to $`D\mathbb Z^2`$, so $`D^{-1}L_i R\in\Gamma`$ and its congruence limit is $`D^{-1}CR`$. The real matrix in (6) follows by taking limits and using

```math
 D^{-1}U(-\beta)D=U(-A\beta/B).
```

In fact $`|\det R|=AB`$, since (5) has index $`AB`$. The two determinant factors cancel. This proves (6).

For $`Z`$, rule (6) holds for **every** fixed positive rational $`A/B`$. Indeed (4) eventually permits the operation on each approximating pair. The same $`R`$ works eventually since (5) uses only fixed congruences. The new multipliers $`n_j A/B`$ still satisfy (4), and (6) passes to the limit. We may replace the real left factor $`D^{-1}`$ by any positive diagonal matrix of determinant $`1/(AB)`$, using the first immediate operation.

## 3. Compatible division on the circle

**Lemma.** Let $`x_n\in\mathbb R/\mathbb Z`$ for $`n\ge1`$ satisfy $`m x_{mn}=x_n`$ for all positive integers $`m,n`$. If the $`x_n`$ miss a common nonempty open interval, then there is a real number $`s`$ such that

```math
 x_n=s/n\pmod1\qquad(n\ge1).
 \tag{7}
```

**Proof.** Consider the compact nonempty set

```math
 E=\bigcap_{j\ge1}\overline{\{x_n:j!\mid n\}} .
```

Its points are exactly the limits along sequences as in (4). For each $`m`$, multiplication by $`m`$ maps $`E`$ onto itself. In one direction use $`m x_n=x_{n/m}`$ when $`m\mid n`$ and note that $`n/m`$ still satisfies (4) along the tail. In the other direction, for any convergent sequence take an accumulation point of the corresponding $`x_{mn}`$.

The set $`E`$ misses the same interval. It cannot contain an irrational point, whose positive integer multiples would be dense. It cannot contain rational points of unbounded denominator either, since the multiples of a rational point of denominator $`q`$ comprise a grid of mesh $`1/q`$. Thus $`E`$ is finite. Multiplication by a common denominator is onto $`E`$, so $`E=\{0\}`$.

Consequently some $`M`$ has $`\|x_{Mn}\|_{\mathbb Z}<1/10`$ for all $`n`$, by compactness of the nested sets defining $`E`$. Let $`r_n`$ be the representative of $`x_{Mn}`$ of absolute value below $`1/10`$. Then $`2r_{2n}=r_n`$ as real numbers since their difference is an integer of absolute value below one. For fixed $`m`$ the number

```math
 m r_{2^k m}-r_{2^k}=2^{-k}(m r_m-r_1)
```

is an integer for every $`k\ge0`$. Hence $`m r_m=r_1`$. Using $`x_n=M x_{Mn}`$ proves (7) with $`s=M r_1`$. ∎

## 4. Rigidity at a horizontal vector

We prove a consequence of the operations of Section 2 and avoidance of a nonempty right-$`\Gamma`$-invariant open set. It will also apply with the two coordinate axes interchanged.

**Lemma.** Suppose $`(U(x),C)\in Z`$. Then $`x`$ is an integer and for every prime $`p`$ the matrix $`C_p U(-x)`$ has exactly one nonzero entry in each row and column. The nonzero entries are units.

**Proof.** There is a nonempty open interval of parameters $`x\bmod1`$ excluded for all such pairs. In fact real lattices of covolume one containing a horizontal vector are dense among lattices of covolume one. The directions of the vectors in any lattice are dense on the circle, so a rotation as small as desired can make a vector horizontal. A primitive horizontal vector, chosen pointing right, extends to an oriented integral basis of the lattice whose matrix is $`a_t U(z)`$ for some $`t,z`$. Thus for some fixed $`t`$ and an open interval of $`z`$, we have $`a_t U(z)\in V`$, by right invariance and openness of $`V`$. Section 2 implies the exclusion for $`Z`$, including all integer translates.

For each prime $`p`$, choose one row of $`C_p`$ having a unit first entry. At least one exists. Write the chosen row as a unit times $`(1,-u_p)`$ with $`u_p\in\mathbb Z_p`$. For each positive integer $`n`$ let $`u_n^*`$ be an ordinary integer agreeing with $`u_p`$ modulo $`p^a`$ whenever $`p^a`$ exactly divides $`n`$ with $`a\ge1`$. This determines $`u_n^*`$ modulo $`n`$ by the Chinese remainder theorem.

Apply (5) with $`AB=n`$, placing each full prime power in $`B`$ if we chose the first row and in $`A`$ if we chose the second row. The lattice condition becomes $`v_1\equiv u_n^* v_2\pmod n`$. Thus we can take

```math
 R=\begin{pmatrix}n&u_n^*\\0&1\end{pmatrix}.
```

The allowed real normalization by $`\mathop{\mathrm{diag}}(1/n,1)`$ yields

```math
 U\left(\frac{x+u_n^*}{n}\right).
```

These parameters modulo one satisfy the compatibility in Section 3, and they miss the common interval. Hence for some real $`s`$,

```math
 \frac{x+u_n^*}{n}\equiv\frac{s}{n}\pmod1
 \qquad(n\ge1).
```

In particular $`b=s-x`$ is an ordinary integer and $`u_n^*\equiv b\pmod n`$ for every $`n`$. All chosen $`u_p`$ therefore equal the same ordinary integer $`b`$ in their respective rings.

It follows that at no prime can both rows have a unit first entry. Otherwise change the choice at that one prime only. The new ordinary integer must agree with $`b`$ in any other $`\mathbb Z_q`$ and hence as an integer. At the changed prime this makes both rows proportional, which contradicts invertibility. This exclusion holds for **every** pair of the form $`(U(x),C)`$ in $`Z`$.

At any prime $`p`$ write the unchosen row as $`(c,d)`$, with $`p\mid c`$ and $`d`$ a unit. We claim $`c=0`$ in $`\mathbb Z_p`$. Otherwise let $`h\ge1`$ be its exact valuation. Use only this row in (5), modulo $`p^h`$, by taking the appropriate one of $`A,B`$ equal to $`p^h`$ and the other equal to one. The condition is just $`p^h\mid v_2`$, so take $`R=\mathop{\mathrm{diag}}(1,p^h)`$. With the real normalization $`R^{-1}`$ on the left the new real matrix is $`U(p^h x)`$. In the new residue matrix the first entry of the unchosen row is $`c/p^h`$, now a unit, while the first entry of the other row is unchanged. This contradicts the preceding exclusion.

Right multiply by $`U(b)\in\Gamma`$. The real matrix becomes $`U(s)`$ and the local matrices now have their rows on the two coordinate axes, in either order. We can realize $`U(ms/n)`$ for every pair of coprime positive integers $`m,n`$. Indeed take $`R=\mathop{\mathrm{diag}}(n,m)`$. For each prime power dividing $`n`$ to its exact exponent impose divisibility on the row supported in the first coordinate, and for each prime power of $`m`$ use the other coordinate. This specifies coprime $`A,B`$ in (5) with $`AB=mn`$, and the real left factor can be $`R^{-1}`$. If $`s\ne0`$, the positive rational multiples of $`s`$ are dense modulo one, contrary to the excluded interval. Thus $`s=0`$ and $`b=-x`$, proving the lemma. ∎

## 5. Obtaining the horizontal vector

For every $`j\ge1`$ apply (1) to $`j!\alpha`$. Choose a positive multiple $`n_j`$ of $`j!`$ such that $`\beta=n_j\alpha`$ has infinitely many partial quotients greater than $`j`$. Fix $`j`$ temporarily. For infinitely many convergents $`p_i/q_i`$ we have

```math
 0\lt q_i|p_i-\beta q_i|<1/j .
```

This is the usual convergent bound from the next partial quotient. Put $`t_i=-\log|p_i-\beta q_i|`$, so $`t_i\to+\infty`$. Use $`\pm(p_i,q_i)^{\mathsf T}`$ as the first column of $`L_i`$ in (3), choosing the sign so the top-left entry in (3) is 1. Complete to an integral basis of determinant one, and add an integral multiple of the first column to the second so that the top-right entry in (3) belongs to $`[0,1)`$. The resulting real matrix has the form

```math
 \begin{pmatrix}1&x_i\\ y_i&1+x_i y_i\end{pmatrix},
 \qquad 0\le x_i<1,\qquad |y_i|<1/j .
```

These matrices are bounded. Taking a subsequence in $`i`$ gives a pair $`(g_j,C_j)`$ for $`n_j`$ with the bottom-left entry of $`g_j`$ of magnitude at most $`1/j`$. Taking a further subsequence in $`j`$ gives an element $`(U(x),C)\in Z`$. By Section 4 we may right multiply the entire sequence of pairs by $`U(-x)\in\Gamma`$. Relabeling the pairs, we now have

```math
 g_j\longrightarrow I_2,\qquad C_j\longrightarrow C,
 \qquad C_p\text{ is diagonal or anti-diagonal for every prime }p .
 \tag{8}
```

All the $`g_j`$ still have both off-diagonal entries nonzero by the fixed-$`n`$ assertion of Section 1.

## 6. Magnifying a deviation at the prime two

We may arrange that the limiting matrix $`C_2`$ in (8) is diagonal. Here and below a prime subscript on the **limit** denotes its local component. If necessary interchange the axes, replacing every pair in the construction and its limiting set by

```math
 (WgW,CW),\qquad W=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
```

To check this change, the forbidden open set becomes $`WV`$ and is still right-$`\Gamma`$-invariant. Real diagonal times are reversed, and simultaneous right multiplication by an integral basis change is still allowed. A basis $`R`$ in (5) for $`CW`$ corresponds to the basis $`WRW`$ for $`C`$. Applying (6) to the latter and changing coordinates back gives the desired residue matrix $`D^{-1}CWR`$ and a real left factor $`W D^{-1}W`$. This is an allowed normalization since we may choose any positive diagonal left factor of determinant $`1/(AB)`$. These observations apply both to each individual multiplier and to the limits. In particular the lemma of Section 4 holds for the transformed set. The real limit in (8) is unchanged.

Write

```math
 g_j=\begin{pmatrix}a_j&b_j\\ c_j&d_j\end{pmatrix},
 \qquad
 C_{j,2}=\begin{pmatrix}r_j&s_j\\ u_j&v_j\end{pmatrix}
 \quad\text{over }\mathbb Z_2\text{ in the second matrix}.
```

For large $`j`$ both $`r_j,v_j`$ are units and $`h_j=v_2(u_j)\to\infty`$, where $`v_2(0)=+\infty`$ and $`v_2`$ here denotes the valuation. Since $`b_j\ne0`$, we may take

```math
 k_j=\min\left(h_j,\ \min\{k\ge0:2^k|b_j|\ge1/8\}\right).
 \tag{9}
```

The inner minimum is over integers. Both arguments of the outer minimum tend to infinity, and $`k_j`$ is always finite.

Apply (6) to the **individual pair for** $`n_j`$, with $`A=2^{k_j}`$ and $`B=1`$. This positive integer multiplier is always allowed, however large $`k_j`$ is. The second row of the residue matrix has first entry divisible by $`2^{k_j}`$ and second entry a unit. Thus (5) only requires divisibility of the second coordinate by $`2^{k_j}`$. Take $`R=D=\mathop{\mathrm{diag}}(1,2^{k_j})`$ and real left normalization $`R^{-1}`$. The new pair for $`2^{k_j}n_j`$ has real matrix and local component at 2 given by

```math
 \begin{pmatrix}
 a_j&2^{k_j}b_j\\ 2^{-k_j}c_j&d_j
 \end{pmatrix},
 \qquad
 \begin{pmatrix}
 r_j&2^{k_j}s_j\\ u_j/2^{k_j}&v_j
 \end{pmatrix}.
 \tag{10}
```

For large $`j`$ the upper-right real entry has magnitude at most $`1/4`$ by minimality in (9). The real matrices are bounded. Take a subsequence converging both in the real matrix and in all fixed congruences. Since (4) still holds for $`2^{k_j}n_j`$, the resulting pair belongs to the limiting set. Its real matrix is $`U(y)`$ with $`|y|\le1/4`$. The lemma of Section 4 forces $`y=0`$.

Now along this subsequence $`2^{k_j}|b_j|<1/8`$ eventually. Thus $`k_j=h_j<\infty`$ and both first-column entries of the second matrix of (10) are units. They remain units in the limit. This contradicts Section 4 at $`U(0)`$. The contradiction proves the theorem. ∎
