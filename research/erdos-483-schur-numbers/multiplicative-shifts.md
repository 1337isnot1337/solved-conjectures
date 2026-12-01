# Multiplicative shifts of a Schur-free colouring

This is a restriction on arbitrary Schur-free colourings, independent of the palette construction. Work in the additive group of a prime field $\mathbb F_p$, with $p\ge3$. Write $G=\mathbb F_p^\times$ and $n=p-1$. For a colouring $c$ of $G$ let

```math
m(g)=\frac1n |\{x\in G:c(gx)\ne c(x)\}|.
```

**Theorem.** If $c$ has $k$ colours and no monochromatic $x+y=z$ with $x,y,z\in G$, then fewer than $512k^3$ multipliers have $m(g)<1/(96k)$. Moreover, every $g$ of multiplicative order at least $512k^3$ satisfies $m(g)>1/(24576k^4)$.

This prime-field formulation retains the growth question. Given a Schur-free colouring of $[1,N]$, take a prime $N<p<2N$ for $N>1$. Colour the residues represented by $\pm j$, $1\le j\le\lfloor p/3\rfloor$, by the colour of $j$. For $p>3$, a signed triple of such representatives cannot wrap through $p$, as their absolute values sum to less than $p$. A signed zero relation gives an ordinary positive Schur triple after rearranging. The remaining nonzero residues are in the middle third of the circle, a single sum-free set. Thus one extra colour suffices. Conversely, restricting a prime-field colouring to $[1,p-1]$ gives a Schur-free interval. The small primes have no bearing on the asymptotics.

## Smoothing one class

Let $A\subset G$ be sum-free of density $\rho>0$. For **any** set $B\subseteq G$ with $|B|\ge64\rho^{-3}$ we claim

```math
\frac1{|B|}\sum_{b\in B}\frac{|A\mathbin{\triangle}bA|}{n}
\ge\frac{\rho^2}{12}.
```

Let $f=1_A$, $K=(n/|B|)1_B$ and $`F=f*K`$, using normalized convolution on the multiplicative group. Thus $F(x)$ is the average of $f(x/b)$ over $b\in B$, $0\le F\le1$ and its mean is $\rho$. Extend $f,F$ by zero at the field element 0. Use normalized Fourier coefficients on $G$; sums over characters below use counting measure. Parseval and Cauchy–Schwarz give

```math
\sum_\chi |\widehat F(\chi)|^2\le\rho,\qquad
\sum_\chi |\widehat F(\chi)|
\le\left(\sum_\chi|\widehat f(\chi)|^2
            \sum_\chi|\widehat K(\chi)|^2\right)^{1/2}
=\sqrt{\frac{\rho n}{|B|}} .
```

Consider the normalized additive triple count $T(F)=n^{-2}\sum_{x,y}F(x)F(y)F(x+y)$. Put $z=x+y$ and $u=x/z$ when $z\ne0$. Expanding $F(uz)F((1-u)z)F(z)$ in multiplicative characters and averaging over $z$ gives

```math
T(F)=\frac1n\sum_{\chi,\psi}
 \widehat F(\chi)\widehat F(\psi)\widehat F(\overline{\chi\psi})J(\chi,\psi),
\qquad
J(\chi,\psi)=\sum_{u\ne0,1}\chi(u)\psi(1-u).
```

The trivial pair contributes $(p-2)\rho^3/n$. All other Jacobi sums have absolute value at most $\sqrt p$, including the cases with one trivial character or trivial product. For any sequence $a$ on the character group, Cauchy–Schwarz with $\chi$ fixed gives $\sum_\psi |a_\psi a_{\overline{\chi\psi}}|\le\sum_\psi |a_\psi|^2$. Therefore the remaining contribution is at most $`\sqrt{p/n}\,\rho^{3/2}/\sqrt{|B|}`$ in absolute value. Since $(p-2)/n\ge1/2$ and $|B|\ge64\rho^{-3}$, this proves $T(F)\ge\rho^3/4$. The classical Jacobi sum estimate is the external analytic input. [Conrad, Theorems 2.4–2.6](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf)

On the other hand $T(f)=0$. Replace the three factors of $T(F)$ one at a time by $f$. Each change is at most $`\rho\|F-f\|_1`$: for fixed value of the changed argument, one unchanged factor is at most 1 and the other sums to $n\rho$. Here the norm uses the uniform probability measure on $G$. Thus $`\|F-f\|_1\ge\rho^2/12`$. Convexity of this norm under the defining average of $F$ proves the claim.

## Passing to the colouring

The classes of densities $\rho_i\ge1/(2k)$ carry at least half the total mass. Their squared densities sum to at least $1/(4k)$ by Cauchy–Schwarz. For any $B$ of size $512k^3$ the preceding claim applies to each of these classes. Each recoloured vertex contributes twice to the sum of the symmetric differences of all colour classes. Thus the average of $m(b)$ over $b\in B$ is at least $1/(96k)$. No set of $512k^3$ multipliers can all have smaller disagreement.

If $g$ has order at least $L=512k^3$, take the first $L$ powers including the identity. The triangle inequality and invariance of normalized Hamming distance under permutation give $`m(g^j)\le j\,m(g)`$. Their mean is at most $(L-1)m(g)/2$. This proves the second assertion.

In particular, colouring by a multiplicative quotient with a large kernel, or by a word changing too seldom along the powers of a generator, cannot give a counterexample. The exact-subgroup case is related to classical estimates for additive patterns inside multiplicative subgroups. The argument here allows approximate agreement, arbitrary sets of multipliers and arbitrary colour classes. It gives no upper bound on $p$ in terms of $k$ for colourings that change frequently. [Alon and Bourgain, *Additive Patterns in Multiplicative Subgroups*](https://cris.tau.ac.il/en/publications/additive-patterns-in-multiplicative-subgroups/)
