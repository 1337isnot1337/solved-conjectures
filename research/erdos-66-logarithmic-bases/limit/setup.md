# The masks and the random choices

We use $`\log`$ for base two and $`\ln`$ for the natural logarithm. Fix $`c>0`$. At each sufficiently large integer $`j`$ put

```math
 X=2^j,\quad d=d(j),\quad z=j/d,\quad h=z d^{0.70},
 \quad T=(\log j)^4,\quad g_j=\frac{c\ln 2}{\pi}j.
```

Here $`d(j)`$ tends to infinity sufficiently slowly, as specified in the [schedule](schedule.md). In particular $`2^{O(d)}=(\log j)^{o(1)}`$. For $`j/3\le k\le j`$, we have $`d(k)/d(j)\to1`$ and $`z_k\asymp z`$. We often omit a subscript when it refers to $`j`$. The intervals $`[X,2X)`$ of the stages are disjoint.

## 1. Ordinary digits

Write $`[a]_m`$ for the representative modulo $`m`$ in $`[0,m)`$. The first modulus is

```math
 W=R\prod_p p^{2a_p}.
```

The row modulus $`R\asymp j`$ is a power of two. There are at most two ordinary primes $`p`$, with $`\log p\asymp z`$ and $`a_p=O(d)`$. Data associated with each prime are used in one consecutive range of stages.

For an integer $`n`$, its raw residue is $`[n]_W`$ and its row is $`i=[n]_R`$. At $`p`$, take the $`2a_p`$ base-$`p`$ digits of $`[n]_{p^{2a_p}}`$, units first, alternating horizontal and vertical. Regard them as elements of $`\mathbb F_p`$. Subtract $`i v_p`$ from this vector over the field, using an initial segment of a fixed rotation vector $`v_p`$. Call the resulting horizontal and vertical vectors $`x,y`$. Each position $`b`$ of the paired vectors has a period $`s_b`$ and a shift $`\tau_b`$, with

```math
 u_b(i)=\tau_b+1+[i]_{s_b}.
```

Positions at different primes have separate parameters. Accept the raw residue when, at each prime,

```math
 y=B_p x+\left(x_b^2/u_b(i)\right)_{1\le b\le a_p}.
```

The diagonal of $`B_p`$ is zero. Other entries are refreshed one at a time. Zero horizontal coordinates are allowed. The denominators are positive integers less than $`p/2`$. For a fixed row and horizontal input there is just one possible vertical vector.

At each prime mark the last $`\min(a_p,K_p)`$ positions, where $`K_p\asymp d^{0.80}`$ is fixed for that prime. For the auxiliary test below, the **point** of the raw residue means all its vectors $`x,y`$ after subtraction of the rotations, **omitting the last pair at each prime**. It contains no row. Omitting the last pair will let us keep the auxiliary choices fixed while varying a new digit pair.

## 2. Auxiliary coordinates

Use one or two further primes $`\sigma`$ with $`\log\sigma\asymp z d^{0.60}`$. Each has parameters $`k_\sigma,m_\sigma\asymp d^{0.01}`$ and modulus $`P_\sigma=\sigma^2 m_\sigma^2`$. All factors $`R,p^{2a_p},P_\sigma`$ are pairwise coprime. Set

```math
 L=W\prod_\sigma P_\sigma,\qquad H=X/L,\qquad
 K=\prod_\sigma k_\sigma m_\sigma.
```

Thus $`K=O(d^{0.04})`$. The schedule gives $`\log W=j-h+O(z d^{0.60})`$ and $`\log H=h+O(z d^{0.60})`$. Write $`l=[n]_L`$ for the full low residue.

In each auxiliary coordinate use the [cyclic set](rows.md) $`E_\sigma`$ with

```math
 |E_\sigma|\sim k_\sigma m_\sigma\sqrt{P_\sigma},
 \qquad r_{E_\sigma}(a)=(1+o(1))k_\sigma^2 m_\sigma^2
```

uniformly on the cycle. In addition to the raw condition require

```math
 [n]_{P_\sigma}\in E_\sigma+\xi_\sigma(\text{point of the raw residue}).
```

One auxiliary prime is live, with independent uniform shifts for distinct points, sampled afresh at every stage. A second one has zero shifts and is called frozen. A frozen coordinate may also be marked.

## 3. Which integers share a variable

The **key** of an admissible low residue consists of

- the row,
- for every physical digit $`a`$ at an ordinary prime, before subtraction of the rotation, its bin $`\lfloor3a/p\rfloor`$,
- at each paired position, the [color](colors.md) of the normalized input $`x_b/u_b(i)`$,
- the exact $`x_b`$ at all marked positions, and the full residue of any marked auxiliary coordinate.

The [schedule](schedule.md) gives an integer correction $`0\le C_j(l)\le 2^{O(z d^{0.60})}=o(H)`$. Assign to $`n`$ the corrected index

```math
 w=\lfloor n/L\rfloor+C_j(l).
```

For each stage, key and integer $`w\in[H/2,3H]`$, take an independent Bernoulli variable with initial probability

```math
 \rho_j(w)=\frac{1}{K}\sqrt{\frac{g_j}{R w}}.
```

In the [last step](finish.md) we allow a factor tending to one from below. All variables at this step are sampled after the rotations, matrices and auxiliary tables are fixed.

Keep $`n\in[X,2X)`$ exactly when it satisfies the residue tests and its variable is one. This defines $`A_j`$. Take $`A=\bigcup_j A_j`$. Our upper and lower estimates will apply simultaneously to every $`n\in[X,4X]`$ for the contribution using a summand at stage $`j`$ and the other at a stage $`k\le j`$. For a fixed positive sum only two largest stages can contribute, since both summands are less than $`2X`$ and one is at least $`X`$.
