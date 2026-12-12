# Replacing a polynomial orbit by full periods

[Transfer lemma](TRANSFER.md) · [Main proof](PROOF.md)

We prove the orbit statement used in the transfer lemma. The proof takes inspiration from the subspaces in [Altman's non-flag counting lemma](https://arxiv.org/abs/2209.14083) and the periodic-orbit method of [Candela and Sisask](https://arxiv.org/abs/1212.3681). We give the details for arbitrary linear forms, interval regions and prescribed residue classes. The only quantitative equidistribution result we use is **one-dimensional** in its parameter.

## 1. Statement and notation

Let $`G/\Gamma`$ be a fixed compact nilmanifold, with $`G`$ connected, simply connected and nilpotent of step at most $`s`$. Let $`a_N\in G`$ vary arbitrarily along a sequence $`N\to\infty`$. We start with $`n\mapsto a_N^n\Gamma`$. Given finitely many lists of integral linear forms $`\psi_1,\ldots,\psi_m`$, we will pass to a subsequence and replace these orbits by periodic data.

For one list let $`z\in\mathbb Z^d`$, impose $`z/N\in R`$ for a fixed bounded convex polytope $`R`$, and impose $`z\bmod b\in E`$. Assume $`0<\psi_j\le1`$ throughout $`R`$. We can include or exclude faces. For each continuous function $`F`$ of $`y\in\overline R`$ and $`m`$ points of $`G/\Gamma`$ consider

```math
 \frac1{N^d}
 \sum_{\substack{z/N\in R\\ z\bmod b\in E}}
 F\big(z/N,(a_N^{\psi_j(z)}\Gamma)_{j=1}^m\big).
 \tag{1}
```

**Orbit lemma.** On one subsequence there are continuous-in-$`t`$ maps $`U_N(c,t)`$ from $`(\mathbb Z/Q_N\mathbb Z)\times[0,1]`$ to $`G/\Gamma`$, common to all the lists, with each $`b\mid Q_N`$. The difference between (1) and the following expression tends to zero for every such $`F`$.

```math
 \frac1{Q_N^d}
 \sum_{\substack{v\in(\mathbb Z/Q_N\mathbb Z)^d\\ v\bmod b\in E}}
 \int_R F\big(y,(U_N(\psi_j(v),\psi_j(y)))_{j=1}^m\big)\,dy .
 \tag{2}
```

The same holds for uniformly converging sequences $`F_N`$ by the bounded masses. The period may be much larger than $`N`$. We never approximate the full-period average by averaging a prefix of length $`N`$ on the strength of periodicity alone.

## 2. Rational coordinates

Write $`\mathfrak g_i`$ for the lower central series of the Lie algebra, starting with $`\mathfrak g_1=\mathfrak g`$ and ending with $`\mathfrak g_{s+1}=0`$. Use the rational structure from $`\Gamma`$ and a rational Mal'cev basis. In exponential coordinates multiplication is the finite Baker–Campbell–Hausdorff polynomial with rational coefficients. The subspaces $`\mathfrak g_i`$ are rational and $`[\mathfrak g_i,\mathfrak g_j]\subseteq\mathfrak g_{i+j}`$. All rationality statements below are in this fixed structure. We use the standard Mal'cev facts, as in [Green and Tao, `2 and Appendix A](https://arxiv.org/pdf/0709.3562v6), in particular the changes between first- and second-kind coordinates, the lattice of a rational subgroup and rational points. Here are the consequences we need.

* Coordinates of the second kind in the Mal'cev basis are integers on $`\Gamma`$ and characterize it. The two coordinate changes are rational polynomial maps. The products of any **fixed** number of elements with bounded-denominator rational coordinates have bounded-denominator coordinates, regardless of numerators.
* Rational elements with a fixed denominator bound represent only finitely many cosets modulo $`\Gamma`$. Multiply each on the right by a lattice element to put it in a fixed compact set. The denominator bound after multiplication is still uniform, so the bounded grid is finite. Also $`\Gamma\cap r\Gamma r^{-1}`$ has finite index in $`\Gamma`$ for any rational $`r`$, by applying the same observation to the orbit of $`r\Gamma`$ under $`\Gamma`$.
* If $`\log r(n)`$ has rational polynomial coefficients of bounded denominators and bounded degree, $`r(n)\Gamma`$ has a period depending only on these bounds and $`G/\Gamma`$. Indeed the second-kind coordinates of $`r(n)^{-1}r(n+q)`$ are rational polynomials in $`n,q`$ of bounded denominators, vanishing at $`q=0`$. Choosing $`q`$ divisible by a common denominator makes all of them integers.
* If $`\mathfrak h`$ is a rational Lie subalgebra in a product, $`H=\exp\mathfrak h`$ has a cocompact lattice by intersecting with the product lattice, or any finite-index subgroup thereof. A horizontal character on this quotient is a continuous homomorphism $`H\to\mathbb R/\mathbb Z`$ trivial on the lattice. In log coordinates it is a real linear form $`\lambda`$ modulo one annihilating brackets. Its coefficients in a rational basis are rational, since it takes integral values on logs of lattice elements spanning the rational structure.

## 3. Splitting the coefficients

After passage to a subsequence we can write, for integer $`n`$,

```math
 a_N^n=h_N(n/N)\,\exp\left(\sum_{i=1}^s n^i b_{i,N}\right)\,r_N(n).
 \tag{3}
```

Here $`h_N`$ converges uniformly on $`[0,1]`$ to a continuous map $`h`$, and $`r_N(n)\Gamma=r_{n\bmod q}\Gamma`$ for a fixed period $`q`$ and fixed rational representatives $`r_c`$. For each $`i`$ there is a fixed rational subspace $`S_i\subseteq\mathfrak g_i`$ containing $`b_{i,N}`$, with

```math
 N^i\|\xi(b_{i,N})\|_{\mathbb R/\mathbb Z}\longrightarrow\infty
 \quad\text{for every rational linear form }\xi
 \text{ nonzero on } S_i.
 \tag{4}
```

To see this, begin with the middle log-polynomial $`n\log a_N`$, and both outside factors equal to the identity. Process degrees $`i=1,\ldots,s`$ in order. The current log coefficient $`u_N`$ of $`n^i`$ lies in $`\mathfrak g_i`$. Pass to a subsequence on which $`N^i\|\xi(u_N)\|`$ has a limit in $`[0,\infty]`$ for every rational linear form on $`\mathfrak g_i`$. This uses countability. Choose a basis from the forms with finite limit for their linear span, write $`D`$ for the matrix of these rows and take $`S_i=\ker D`$ inside $`\mathfrak g_i`$.

For a fixed rational right inverse $`J`$ of $`D`$, choose integral vectors $`m_N`$ with $`Du_N-m_N=O(N^{-i})`$. Set

```math
 e_N=J(Du_N-m_N),\qquad v_N=Jm_N,\qquad
 b_{i,N}=u_N-e_N-v_N .
```

The empty matrix case just uses zero corrections. We have $`b_{i,N}\in S_i`$. If a rational $`\xi`$ nonzero on $`S_i`$ violated (4), there would be a subsequence with bounded $`N^i\|\xi(b_{i,N})\|`$. Choose a fixed positive integer $`l`$ clearing the denominators of $`\xi J`$. Then $`N^i\|l\xi(u_N)\|`$ is bounded there, because $`l\xi(v_N)`$ is integral and $`e_N=O(N^{-i})`$. Its previously selected limit must be finite. This puts $`l\xi`$ in the row span of $`D`$, a contradiction.

Multiply the current middle factor on the left by $`\exp(-n^i e_N)`$ and on the right by $`\exp(-n^i v_N)`$, absorbing the inverse factors into the outside factors in the required order. Bracket terms involving the new corrections have degree higher than $`i`$ because the middle logarithm has no constant term. Every coefficient in degree $`j`$ remains in $`\mathfrak g_j`$, so the process terminates and leaves each processed coefficient fixed. Passing to further subsequences makes each bounded $`N^i e_N`$ converge. This gives the asserted convergence on the left. The product on the right has rational log-polynomial coefficients of uniformly bounded denominator. Section 2 gives a common period and a finite set of possible cosets. Select a subsequence with the whole periodic word of cosets fixed. This proves (3)–(4).

## 4. A joint equidistribution calculation

For a list $`\Psi=(\psi_j)_{j=1}^m`$ let $`\mathfrak h`$ be the Lie algebra generated by all the vectors

```math
 \big(\psi_j(v)^i u\big)_{j=1}^m,\qquad
 v\in\mathbb Z^d,\quad u\in S_i,\quad 1\le i\le s.
 \tag{5}
```

It is rational. Put $`H=\exp\mathfrak h`$, let $`\Lambda`$ be the intersection of $`\Gamma`$ with all $`r_c\Gamma r_c^{-1}`$, and put $`\Delta=H\cap\Lambda^m`$. Section 2 makes $`H/\Delta`$ compact. Define

```math
 Z_N(z)=\exp\left(\left(\sum_i\psi_j(z)^i b_{i,N}\right)_{j=1}^m\right)\in H.
```

For each fixed residue class $`z\bmod l`$, the joint measure of $`z/N`$ and $`Z_N(z)\Delta`$ on $`z/N\in R`$, with mass $`N^{-d}`$ per point, tends to Lebesgue measure on $`R`$ divided by $`l^d`$, times Haar probability on $`H/\Delta`$.

Here is the proof. It suffices to show Haar equidistribution for each fixed positive-volume convex subpolytope, since a fine box partition then handles continuous dependence on $`z/N`$. Boundaries have negligible mass. The trivial group causes no difficulty. Suppose along a subsequence that a fixed real Lipschitz function on $`H/\Delta`$ of Haar mean zero has average outside $`(-\epsilon,\epsilon)`$ for some $`\epsilon>0`$. It suffices to test Lipschitz functions by uniform approximation.

We use [Green and Tao, Theorem 2.9](https://arxiv.org/pdf/0709.3562v6#page=13). On any line $`z=z_0+lvn`$ the orbit is a polynomial sequence for the rational filtration on $`H`$ induced by the product lower central series of $`G`$. Indeed the log coefficient of $`n^j`$ belongs to $`\mathfrak h`$ by interpolation and to $`(\mathfrak g_j)^m`$ for $`j\ge1`$. To see the polynomial property, remove the constant by left multiplication. Successively remove the lowest nonzero degree $`j`$ in the remaining logarithm, with coefficient $`X_j`$, by left multiplication by $`\exp(-n^j X_j)`$. Brackets preserve the filtration and only affect higher degrees at this step. This expresses the sequence as a product of polynomial sequences, since $`n^j`$ is an integer combination of $`\binom{n}{u}`$ for $`1\le u\le j`$ and $`X_j`$ lies in every such filtration level. See [Green and Tao, Proposition 6.2 and Lemma 6.7](https://arxiv.org/pdf/0709.3562v6).

Consequently any segment of length $`M`$ on such a line with absolute average at least $`\epsilon/2`$ has a nontrivial horizontal character from a **fixed finite set** for which the coefficient of $`\binom{n}{i}`$ of the character polynomial is within $`O(M^{-i})`$ of an integer for every $`i\ge1`$. Indeed choose the theorem's discrepancy parameter sufficiently small for the test function and the fixed Mal'cev basis. The bounds on the character and the smoothness norm are then independent of the direction, starting point, sequence coefficients and length. Bounded character norm leaves only finitely many characters.

For each possible character, with linear form $`\lambda`$, choose the largest $`i`$ for which

```math
 u\longmapsto\lambda\big((\psi_j(v)^i u)_{j=1}^m\big)
 \tag{6}
```

is nonzero on $`S_i`$ for some integer $`v`$. This exists by (5) since $`\lambda`$ kills brackets. Take one nonzero integer direction $`v`$ for which (6) is nonzero on the respective space for **every** character. We can avoid finitely many proper polynomial zero sets, by choosing a witness $`u`$ for each character and taking the product of the resulting nonzero polynomials in $`v`$.

On this direction all terms of higher degree for that character vanish identically, including after translation, by maximality of $`i`$. The coefficient of $`\binom{n}{i}`$ is exactly

```math
 i!\,l^i\lambda\big((\psi_j(v)^i b_{i,N})_{j=1}^m\big).
 \tag{7}
```

It is a fixed rational functional of $`b_{i,N}`$ nonzero on $`S_i`$. Thus (4) rules out the required proximity for every $`M\ge cN`$, for any fixed $`c>0`$ and all sufficiently large $`N`$.

Finally partition the residue class in the dilated subpolytope into maximal chains of step $`lv`$. There are $`O_{l,v,R'}(N^{d-1})`$ chains for a fixed subpolytope $`R'`$, since each starts within bounded distance of a face. For sufficiently small fixed $`c`$, chains shorter than $`cN`$ have too little total mass to account for the discrepancy, by boundedness of the test function and positive volume. Some chain of length at least $`cN`$ must have absolute average at least $`\epsilon/2`$, a contradiction. This proves the joint measure assertion.

## 5. Rationals with the same limiting measures

Choose rational $`b'_{i,N}\in S_i`$ within $`N^{-i-1}`$ of $`b_{i,N}`$. They too satisfy (4). The sequence

```math
 p'_N(n)=\exp\left(\sum_i n^i b'_{i,N}\right)
```

is periodic modulo $`\Lambda`$, by Section 2 applied to that finite-index lattice. Take $`Q_N`$ a common multiple of this period, $`q`$, and all the test moduli $`b`$. Use

```math
 U_N(c,t)=h(t)\,p'_N(c)\, r_{c\bmod q}\Gamma .
```

This is well-defined because $`\Lambda`$ lies in every $`r_a\Gamma r_a^{-1}`$. In particular on each fixed residue class of the parameters modulo $`l=\mathrm{lcm}(b,q)`$, the operation of inserting the right translates after the middle orbit is a well-defined continuous map on $`H/\Delta`$.

For (1), split into these classes and use (3) and Section 4, using uniform convergence of $`h_N`$ and uniform continuity of the induced observables on the compact domains. For (2) the distribution of the middle orbit on uniform residues $`v\bmod Q_N`$ is exactly its distribution on an integer box $`[1,L_N]^d`$ for **any** multiple $`L_N`$ of $`Q_N`$, also with the specified class modulo $`l`$. Choose $`L_N\ge N`$. Condition (4) continues to hold with $`L_N^i`$ in place of $`N^i`$ for the rational coefficients. The argument of Section 4 for the middle orbit applies on the unit box, with no restriction on the values of the forms there. It gives the same Haar measure and the same class mass $`l^{-d}`$. In (2) the macroscopic variable $`y`$ is already integrated independently. Thus the two expressions have the same limit, proving the orbit lemma.
