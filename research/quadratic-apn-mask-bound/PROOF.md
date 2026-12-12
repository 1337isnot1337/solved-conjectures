# How many components of a quadratic APN map must be non-bent?

Let $`V`$ and $`Y`$ be binary vector spaces of dimension $`2m`$. A map $`F:V\to Y`$ is almost perfect nonlinear (APN) if for each $`x\ne0`$ every value of $`F(z+x)+F(z)`$ occurs at most twice. A Boolean function on $`V`$ is bent if all its unnormalized Walsh coefficients have absolute value $`2^m`$.

**Theorem.** There is an absolute constant $`c>0`$ such that for every $`m\ge2`$ and every quadratic APN map as above,

```math
\#\{b\in Y^\vee\setminus\{0\}: b\circ F\text{ is not bent}\}
  \ \ge\ c\,2^m\sqrt{\frac{m}{\log(2m)}}.
```

All rank and polynomial arguments are over the binary field. We use real arithmetic for counting, entropy and Fourier estimates. Logarithms are to base two. Constants in the proof are absolute unless a parameter is displayed.

The main steps are to find a dense part of the set of masks with large radicals, and then to rule out that density by studying alternating forms on the input space. The second step is proved in [the matrix argument](MATRICES.md), including the estimates that control directions outside the dense set.

## 1. Two constraints on the masks

Write $`M=2^m`$ and let $`A_b`$ be the alternating form

```math
A_b(x,z)=b\big(F(x+z)+F(x)+F(z)+F(0)\big).
```

The dependence on $`b`$ is linear. Identify a bilinear form with its map $`V\to V^\vee`$. Put $`K_b=\ker A_b`$ and $`d_b=\dim K_b`$. Define

```math
E=\{b\in Y^\vee:d_b>0\},\qquad C=\frac{|E|}{M}.
```

Thus $`0\in E`$. The other members are precisely the masks counted in the theorem. Indeed the square of the Walsh coefficient at $`a\in V^\vee`$ equals

```math
2^{2m}\sum_{x\in K_b}(-1)^{b(F(x)+F(0))+a(x)}.
```

This follows by grouping the terms in the square by the difference $`x`$ of the inputs. On the radical the exponent is linear, and we can choose $`a`$ making it zero there.

First, for nonzero $`x`$, the map $`z\mapsto F(x+z)+F(x)+F(z)+F(0)`$ is linear with kernel exactly $`\{0,x\}`$ by APN. Its image is a hyperplane, so $`x`$ lies in exactly one $`K_b`$ indexed by a nonzero mask. Consequently

```math
K_b\cap K_{b'}=0 \quad (b,b'\ne 0,\ b\ne b'),
\qquad
\sum_{b\in E\setminus\{0\}}(2^{d_b}-1)=M^2-1.
\tag{1}
```

Second, $`1_E`$ has Boolean degree at most $`m`$. In fact it is one plus the Pfaffian of $`A_b`$. The Pfaffian is homogeneous of degree $`m`$ in the matrix entries and its square is the determinant. This also follows in characteristic two by pairing inverse permutations in the determinant expansion, leaving just perfect matchings. In particular, $`|E|\ge M`$. We use here and below the elementary minimum weight bound. A nonzero multilinear binary polynomial of degree at most $`j`$ in $`s`$ variables has at least $`2^{s-j}`$ ones. Fixing all variables outside a monomial of maximum degree leaves that monomial and hence at least one nonzero value per fixing.

It suffices to rule out a sequence with

```math
m\to\infty,\qquad C^2\log(2m)=o(m).
\tag{2}
```

Indeed the ratio of the proposed left side to the right side with $`c=1`$ is positive for each fixed $`m\ge2`$, and $`|E|-1\ge |E|/2`$. Work along a hypothetical sequence (2), and put $`h=\log(2C)`$.

There are at least two nonzero masks in $`E`$. For any one of them, all the others have radical dimension at most $`2m-d_b`$. Covering the vectors outside $`K_b`$ by these others needs at least

```math
\frac{2^{2m}-2^{d_b}}{2^{2m-d_b}-1}=2^{d_b}
```

parts. Hence $`d_b\le m+\log C`$. Take

```math
S=\{b\in E\setminus\{0\}:d_b\ge m-\log(4C)\}.
```

The remaining nonzero masks contribute at most $`M^2/4`$ to (1). Therefore $`|S|\ge M/(2C)`$, and every mask in $`S`$ has radical dimension $`m+O(h)`$.

## 2. A sparse polynomial support forces additive energy

For a subset $`Z`$ of a binary vector space write $`\mathcal E(Z)`$ for the number of ordered quadruples in $`Z`$ summing to zero. We show

```math
\mathcal E(S)\ \ge\ \frac{|S|^4}{|E|}\exp(-16C).
\tag{3}
```

This step uses only $`S\subseteq E`$, the degree bound and $`|E|=CM`$.

Fix $`s\in S`$ and take $`m-2`$ independent random choices of uniform linear functionals on the mask space. Consider the nonzero differences $`y+s`$ for $`y\in E\setminus\{s\}`$ killed by all the chosen functionals. They must have an odd dependence. Otherwise some linear functional takes value one on all these differences, since that assignment respects every linear relation. Adding it to the list would cut out an affine subspace through $`s`$ meeting $`E`$ only there. Its indicator times $`1_E`$ would have degree at most $`2m-1`$ and weight one, which is impossible.

A minimal odd dependence consists of $`j\ge3`$ distinct vectors of rank $`j-1`$, for some odd $`j`$. Indeed any proper even dependence could be removed. Its probability of survival is $`(4/M)^{j-1}`$. The original $`j`$ masks sum to $`s`$.

To count potential dependences over all $`s\in S`$, first count ordered $`j`$-tuples in $`E`$ with sum in $`S`$. For a set $`Z`$ write $`\widehat Z(\chi)=\sum_{z\in Z}\chi(z)`$ and average over all binary characters. By orthogonality and Hölder the count is at most

```math
|E|^{j-3}\,\mathbb E_\chi |\widehat S(\chi)|\,|\widehat E(\chi)|^3
\ \le\ |E|^{j-3}\mathcal E(S)^{1/4}\mathcal E(E)^{3/4}
\ \le\ \mathcal E(S)^{1/4}|E|^{j-3/4}.
```

Each actual minimal dependence occurs in $`j!`$ orders. Counting the expected number that survive, and only then enlarging the numerical sum to all positive integers, gives

```math
|S|\le
\mathcal E(S)^{1/4}|E|^{1/4}
\sum_{j\ge1}\frac{(4C)^{j-1}}{j!}
\ \le\ \mathcal E(S)^{1/4}|E|^{1/4}\exp(4C).
```

This proves (3). The survival probability was used only for the minimal dependences.

## 3. From energy to a dense flat

By (3) and $`|S|\ge M/(2C)`$ we have $`\mathcal E(S)\ge |S|^3/L`$ with $`L\le\exp(O(C))`$. The polynomial Balog–Szemerédi–Gowers theorem, for example [Reiher and Schoen, Theorem 1.2](https://doi.org/10.1007/s00493-024-00092-5) with $`\varepsilon=1/2`$, yields $`S'\subseteq S`$ with

```math
|S'|\ge |S|\exp(-O(C)),\qquad |S'+S'|\le |S'|\exp(O(C)).
```

The ambient group has exponent two. By [Gowers, Green, Manners and Tao, Theorem 1.2](https://arxiv.org/pdf/2311.05762#page=2), $`S'`$ is covered by $`\exp(O(C))`$ cosets of a subspace of size at most $`|S'|`$. Some such affine flat contains at least $`M\exp(-O(C))`$ points of $`S`$. It has dimension $`m+O(C)`$, and the density of $`S`$ in it is at least $`\exp(-O(C))`$.

This contradicts the [matrix lemma](MATRICES.md) with the linear family $`b\mapsto A_b`$, by (1), (2) and the definition of $`S`$. This proves the theorem.

The argument gives no classification of the possible Walsh spectra, and does not assume that the non-bent components all have the same Walsh amplitude.
