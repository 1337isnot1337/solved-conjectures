# The random variables and the sizes of the parameters

All logarithms in the construction are to base two. The index $`j`$ runs over all sufficiently large integers. Put

```math
 X=2^j,\quad d=(\log j)^{1/4},\quad z=j/d,\quad
 h=z d^{0.70},\quad g=j/d^{0.04},\quad T=\exp(d^2).
```

Here $`\exp`$ has its usual base $`e`$. Quantities for an earlier index $`k`$ are defined by the same formulas at $`k`$. When comparing stages with $`j/3\le k\le j`$, unindexed bounds use the parameters at $`j`$. On this range $`z_k\asymp z`$, $`d_k/d\to1`$, and $`g_k\asymp g`$. In particular $`\exp(O(d^2))=j^{o(1)}`$. We use $`D`$ in bounds for a quantity at most $`\exp(O(d\log d))`$. Its implied constant can increase from one occurrence to the next. Any fixed power of such a bound is still $`o(T)`$.

We describe the data for one stage. Their changes between stages are specified separately.

## 1. Residues

The first modulus is

```math
 W=R\prod_p p^{2a_p}.
```

Here $`R\asymp j`$ is a power of two. There are at most two active odd primes $`p`$, with $`\log p\asymp z`$, and $`a_p=O(d)`$. All primes have distinct lifetimes, with a prime used only in one consecutive range of stages. We call $`u\bmod W`$ the raw residue and $`i=[u]_R`$ its row. Brackets with subscript $`m`$ denote the representative in $`[0,m)`$.

At $`p`$ use the $`2a_p`$ base-$`p`$ digits of $`[u]_{p^{2a_p}}`$, units first, alternating horizontal and vertical. Regard these as a vector over $`\mathbb F_p`$. Subtract

```math
 i v_p + 2^{[i]_{J_p}}\mathbf 1
```

in that vector space. The vector $`v_p`$ is fixed throughout the lifetime, using initial segments when the exponent changes, and $`J_p\asymp d^4`$ is an integer fixed for the same time. Write $`x,y`$ for the resulting horizontal and vertical vectors. We call the tuple of all these translated-back vectors the point of $`u`$. It does not include the row.

Partition the $`a_p`$ pairs into groups. For a group of $`e`$ pairs identify each of the two coordinate spaces with $`\mathbb F_{p^e}`$ in a fixed basis. Accept the point if at each prime

```math
 y=B_p x+ F(x),\qquad
 F(x)_b=\lambda_b x_b^2/(\tau_b+\nu_b),\qquad
 x_b\ne0,\quad 1\le\nu_b\le s_p
```

for some choice of labels $`\nu_b`$, one per group $`b`$. The matrix $`B_p`$ is over $`\mathbb F_p`$. The scalar $`\lambda_b`$ is nonzero. The integer $`s_p\asymp d^{10}`$ is fixed for a prime's lifetime. The choices of $`\tau_b`$ ensure all denominators are nonzero. Labels are unique at an accepted point because $`x_b\ne0`$ and $`s_p<p`$. Let $`r`$ count all groups and $`S=\prod_b s_{p(b)}`$ count all label vectors. We arrange

```math
 2^r\le d^{0.01},\qquad S\le D.
```

Some groups are marked. In total they contain $`O(d^{0.80})`$ pairs. At each prime the marked groups include the last $`\min(a_p,\lceil c_0 d^{0.80}\rceil)`$ pairs for a fixed $`c_0>0`$.

## 2. An auxiliary cyclic coordinate

There are one or two further distinct odd primes $`\sigma`$, different from the first primes, with $`\log\sigma\asymp z d^{0.60}`$. Write $`G=\prod_\sigma\sigma^2`$, $`L=WG`$. For each such prime take a set $`E_\sigma`$ of residues modulo $`\sigma^2`$ with all ordered cyclic sum counts between one and an absolute constant. In particular $`|E_\sigma|\ll\sigma`$. Require

```math
 n\bmod\sigma^2\in E_\sigma+\xi_\sigma(\text{point of }n\bmod W).
```

For one of the primes, called live, the shifts are independent and uniform for distinct points at this stage. The choices are independent between stages. For a second prime the shifts can be zero. The set $`E_\sigma`$ stays fixed for that prime. Thus once the two points are specified, any prescribed sum in a shared cyclic coordinate has between one and a constant number of representations. A prime with zero shifts can be marked, in which case its entire residue will be recorded.

The full low residue is $`l=[n]_L`$. We write

```math
 H=X/L,\qquad \log H=h+O(z d^{0.60}).
```

In particular $`\log L=j-h+O(z d^{0.60})`$.

## 3. Which random choices are shared

The key of an admissible low residue consists of the following data.

1. Its row and all parabola labels.
2. For each physical digit $`a`$ at a prime $`p`$, **before** the translation is subtracted, the bin $`\lfloor 3a/p\rfloor`$.
3. The full horizontal coordinates in marked groups, and any marked auxiliary residue.

For a fixed target, two bin labels determine an outgoing carry from the incoming carry and the target digit, whenever the pair is possible. Indeed the two digit intervals have total diameter less than $`p`$, so their sum is determined by its residue. This determines the entire carry list by induction starting with carry zero.

For each stage choose a deterministic correction $`c(l)`$ with

```math
 0\le c(l)\le 2^{O(z d^{0.60})}=o(H).
```

Its only purpose is to pass between two low moduli. For an actual integer $`n`$ set

```math
 w(n)=\lfloor n/L\rfloor+c(l).
```

Give each pair (key, integer $`w`$) an independent Bernoulli variable of probability

```math
 \rho=\frac{\sqrt g}{S\sqrt{RH}}.
```

Use separate variables at different stages. These choices are made after fixing the matrices, rotations and auxiliary shifts. Keep an integer in $`[X,8X]`$ if it passes all residue tests and its variable is one. Let $`A_j`$ be the resulting set.

## 4. What suffices

Take $`A=\bigcup_j A_j`$. It suffices to show the following bounds simultaneously outside finitely many stages, always with absolute implied constants.

- For $`4X\le n\le8X`$, there are $`\gg g`$ ordered pairs in $`A_j^2`$ with sum $`n`$.
- For $`X\le n\le16X`$, there are $`O(g)`$ ordered representations with one element in $`A_j`$ and the other in any $`A_k`$ with $`k\le j`$, in that order.

The lower intervals cover a tail. At most five possible largest stages contribute to any given positive sum, and the other orientation costs at most a factor of two. Overlap of sets from different stages presents no difficulty for these two applications.
