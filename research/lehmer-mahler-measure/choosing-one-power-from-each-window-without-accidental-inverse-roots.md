# Choosing one power from each window without accidental inverse roots

A binary word records a subset of the positions $`0,\ldots,n-1`$ by its polynomial in $`T`$. Call a nonzero difference of two words **clean** if it has no pair of complex roots $`z,z^{-1}`$ with $`z`$ not a root of unity. An initial power of $`T`$ does not affect the test.

For every fixed $`k\ge1`$ there are disjoint rational open intervals $`I_1,\ldots,I_k\subset(0,1)`$ with the following property at every width $`n`$. Among all words choosing exactly one position from each $`nI_i`$, **every two distinct words have clean difference**. This gives a Cartesian product of size $`\gg_k n^k`$ for large $`n`$, a positive fraction of the entire weight-$`k`$ layer. There is also a quantitative construction allowing $`k`$ to grow. Set, for sufficiently large $`n`$,
```math
 R=\left\lceil C\ln(2k)
       \left(\frac{\ln n}{\ln\ln n}\right)^3\right\rceil,
 \qquad w=\left\lfloor\frac{n}{(R+1)^{k-1}}\right\rfloor .             \tag{1}
```
Whenever $`w\ge1`$, there are $`k`$ explicit integer intervals of length $`w`$ on which all $`w^k`$ words have this property. One may take $`C=32`$ for all sufficiently large $`n`$. For $`k=o(\ln n/\ln\ln n)`$ each length is $`n^{1-o(1)}`$. With $`k\sim\ln n/(6\ln\ln n)`$ the side length is $`n^{1/2+o(1)}`$ and the log cardinality is $`(1/12+o(1))(\ln n)^2/\ln\ln n`$.

## A finite test in the original prime cycle

At $`n=\lceil\log_2p\rceil`$, let $`x\in\mathbb F_p^\times`$ have multiplicative order greater than $`\sqrt p`$. Write $`h=-n^{-1}\ln\Pr(W(x)=W'(x))`$ for independent uniform binary words of width $`n`$. On either collection of windows, put $`A_i=\{x^j:j\text{ in window }i\}`$. Either every choice of positions gives a distinct sum, or the observed multiplier satisfies
```math
 h\gg\frac{\ln(2+\ln(2k))}{\ln(4k)}.                                    \tag{2}
```
Indeed a collision gives a clean signed return of width at most $`n`$ and weight at most $`2k`$. The local norm estimate applies to this single word: a sufficiently slow mark has a marked reciprocal nontorsion unit of degree $`d\ll nh/\ln(2+1/h)`$ and log Mahler measure $`H\ll h`$. A clean word cannot vanish there. Its nonzero integral norm is divisible by $`p`$ and is at most $`(2k)^d e^{nH}`$. Inverting $`1\ll h[1+\ln(2k)/\ln(2+1/h)]`$ gives (2). [Growth forced by a single word](one-signed-return-and-its-reversal-at-a-high-order-multiplier.md#growth-already-forced-by-one-passing-word)

In particular, on every sequence with $`h\to0`$ the fixed macroscopic $`k`$ windows give $`|A_1+\cdots+A_k|=\prod_i|nI_i\cap\mathbb Z|`$ eventually, for each $`k`$. Growing ranks can also be prescribed. For example, taking $`k=\lfloor\min(\sqrt{\ln n},e^{1/\sqrt h})\rfloor`$ gives $`k\to\infty`$, $`w=n^{1-o(1)}`$ and $`h\ln(4k)\to0`$, so (2) forces exact injectivity. These sums all use the same multiplier and the original positions.

## An elementary construction with growing rank

Take $`s_1=0`$ and $`s_{j+1}=R(s_j+w)`$. The windows are the integer intervals $`[s_j,s_j+w)`$; the recurrence gives $`s_j+w\le (R+1)^{j-1}w`$. With a single differing choice the difference is a translated binomial with roots of unity. With two differing choices, a nonzero common root $`z,z^{-1}`$ would give equal sums of two powers of $`z`$ and equal sums of their inverses. The common sum is nonzero for nontorsion $`z`$. Dividing it by the common inverse sum gives equality of products, hence equality of the two unordered pairs. Distinct powers of $`z`$ have distinct exponents, and the disjoint windows determine which exponent comes from which pair member.

With at least three differing choices, write the difference as $`F=U+T^{s_j}V`$ at the last differing window. Here $`V`$ is a difference of two different monomials of degrees below $`w`$, and all exponents of $`U`$ are below $`L=s_{j-1}+w`$. If $`z,z^{-1}`$ are nontorsion roots, then $`V(z)\ne0`$ and $`z`$ is a root of
```math
  T^L\bigl(U(T)U(T^{-1})-V(T)V(T^{-1})\bigr).                            \tag{3}
```
The Laurent expression in parentheses has nonzero constant term, since $`U`$ has at least four nonzero coefficients of modulus one and $`V`$ has two. Thus $`d=[\mathbb Q(z):\mathbb Q]\le 2L`$. Trimming the initial monomial from $`F`$ makes $`z`$ an algebraic unit. Applying the logarithmic height to $`z^{s_j}=-U(z)/V(z)`$ gives
```math
 (s_j-L)\ln M(z)\le d\ln(2k).                                             \tag{4}
```
Indeed, at an archimedean place the larger of the two polynomial evaluations is at most $`2k\max(1,|z|)^L`$. At a finite place the unit coefficients give the same bound with factor one. Summing the projective height of $`[U(z):V(z)]`$ and using the product formula proves (4). The inequality $`s_j=RL`$ now contradicts Dobrowolski's lower bound $`\ln M(z)\gg(\ln\ln n/\ln n)^3`$ for nontorsion units of degree at most $`2n`$, with bounded degrees absorbed in the constant. More explicitly, Voutier gives $`\ln M(z)>(\ln\ln d/\ln d)^3/4`$ for $`d\ge3`$. The ratio decreases above $`e^{\mathrm e}`$ and is positive at each smaller degree at least three. Degree two has a fixed positive gap. For sufficiently large $`n`$ this yields $`\ln M(z)\ge(\ln\ln n/\ln n)^3/8`$ throughout and justifies $`C=32`$ in (1). Finally $`\ln(R+1)=(3+o(1))\ln\ln n`$ at the displayed optimizing choice of $`k`$, giving the claimed asymptotic size. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401) · [Voutier's explicit constant](https://doi.org/10.4064/aa-74-1-81-95)

## Macroscopic windows at every fixed rank

Use exponent coordinates $`(a,b)\in\mathbb Z^{2k}`$ for the two words. We show that all bad configurations with distinct positions within each word belong to a finite union of rational linear subspaces, none containing the diagonal $`D=\{(a,a)\}`$. Here we exclude identical unordered words from the bad configurations.

Start in the full exponent space. At each step work in a rational subspace $`S`$ and its saturated integer lattice. Stop and retain $`S`$ if $`D\not\subset S`$. Otherwise the coordinate change $`(a,b)\mapsto(a,b-a)`$ identifies its lattice with $`\mathbb Z^k\oplus\Lambda`$ for a saturated sublattice $`\Lambda\subset\mathbb Z^k`$. On the corresponding torus choose coordinates $`X_1,\ldots,X_k`$ for the free summand and $`Y`$ for a basis of the remaining parameters. The word difference is the restriction to the exponent curve of the Laurent form
```math
              G(X,Y)=\sum_{i=1}^k X_i(1-Y^{v_i}).                        \tag{5}
```
The vectors $`v_i`$ give the individual coordinates of $`b-a`$ in these parameters. To test inverse pairs use both $`G`$ and $`G^\iota(X,Y)=G(X^{-1},Y^{-1})`$. If at most two $`v_i`$ are nonzero, every word difference involves at most two choices; the elementary pair argument applies whenever the unordered words differ.

If at least three $`v_i`$ are nonzero, work first over the field $`\overline{\mathbb Q}(Y)`$. The Laurent form (5) is irreducible as a linear form in independent $`X_i`$, and its Newton polytope is a simplex of dimension at least two. Its inverse form is irreducible with the negative simplex. These polytopes are not translates, so the forms have no common factor over this field. In the full Laurent ring, every common irreducible factor must therefore depend only on $`Y`$ up to a Laurent monomial. Such a factor divides all the coefficients $`1-Y^{v_i}`$. If it vanishes at the point on the exponent curve with parameter $`z`$, all $`z^{b_i-a_i}=1`$. For nontorsion $`z`$ this forces $`b=a`$. In particular codimension-one components do not contribute to the bad configurations.

There are finitely many remaining irreducible components of the common zero set, all of codimension at least two. On each component the rank-one torus theorem gives a nonzero character, selected from a fixed bounded list, that vanishes as an additive linear functional on the exponent vector. In detail the point has coordinates $`(z^{e_1},\ldots,z^{e_{\dim S}})`$ in a basis of the current lattice. A multiplicative relation on this point gives $`z^{b\cdot e}=1`$ and hence $`b\cdot e=0`$. All twists in this application are one; even a root of unity on the right of the character equation would force the same zero exponent and the right side to be one. Divide the character by its content and recurse in its connected kernel. Dimension strictly decreases, and every node has only finitely many children. This proves the finite-union claim. [Amoroso, Leroux and Sombra, Theorem 3.1 and Remark 3.2](https://www.maia.ub.edu/~sombra/publications/Surdetermine/SparsePolys.pdf#page=11)

Choose distinct rational $`0<c_1<\cdots<c_k<1`$ so that $`(c,c)`$ is outside the retained subspaces; their intersections with $`D`$ are proper. Small disjoint rational intervals about these coordinates keep the whole product for $`(a/n,b/n)`$ outside the same union. This gives the first assertion. For a finite separation estimate, choose for each retained subspace an integral normal not annihilating $`D`$. If $`A\ge1`$ bounds their coefficient magnitudes, take $`B=4A+4`$ and $`c_i=B^{i-k-1}`$. Each nonzero diagonal normal evaluates there to a multiple of $`B^{-k}`$ of magnitude at least $`B^{-k}`$, by positional dominance. Radius $`B^{-k}/(8kA)`$ suffices. The rank-one theorem describes its constants as effectively calculable; the growing-rank estimate (1) uses the separate degree bound (3) and requires no evaluation of those constants.
