# Signed words in the kernel over seven elements

[Setup and short-word result](README.md) · [Sources](SOURCES.md) · [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352)

**12 December 2026.** Suppose $A$ is the adjacency matrix of a Conway graph. Write $`S=I+2A-J`$, $`C=\mathop{\mathrm{im}} S`$ and $`K=\ker S`$ over $`\mathbb F_7`$. Put

```math
K_0=K\cap\mathbf1^\perp=\ker(A+4I).
```

The last equality follows by summing the equations, since $`18\ne0`$ modulo seven. We prove that the only words of $`K_0`$ with one zero and 98 entries equal to $`\pm1`$ are the 99 columns of $S$ and their negatives. This gives a second recovery argument that uses no finite search.

## Binary words

For any integral lift $t$ of a word in $K$, put $`s=\sum_i t_i`$. The projections $p,q$ to the negative and positive restricted eigenspaces are

```math
p=\frac{3t-At+(s/9)\mathbf1}{7},\qquad
q=\frac{4t+At-(2s/11)\mathbf1}{7}.
```

The equation $`At\equiv 3t+4s\mathbf1`$ implies that the coordinates of $p$ have a common fractional part $`a=\{4s/9\}`$ and those of $q$ a common fractional part $`b=\{6s/11\}`$. Both vectors have mean zero. A mean-zero vector of length 99 with common fractional part $a$ has square at least $`99a(1-a)`$, by summing $`(x-a)(x-a+1)\ge0`$ over its coordinates $x$.

Suppose $t$ is binary. Write $`f(u)=u(1-u)`$. Since $`p+q=t-(s/99)\mathbf1`$ has common fractional part $`\{a+b\}`$, its square is exactly $`99f(\{a+b\})`$. By orthogonality,

```math
f(\{a+b\})\ge f(a)+f(b).
```

The right side minus the left side is $`2ab`$ for $`a+b\le1`$ and $`2(1-a)(1-b)`$ otherwise. Equality is necessary, and one of the fractions vanishes. Its projection has square zero.

Thus every nonconstant binary word of $K$ gives an equitable partition. The two possible equations are

```math
At=3t+(s/9)\mathbf1
\quad\text{or}\quad
At=-4t+(2s/11)\mathbf1 .
```

Conversely either equation places the word in $K$. Every nonempty support meets the neighborhood of every exterior point. Within $`K_0`$ the sum is divisible by seven, so only weights 63 and 77 are possible besides zero, recovering [Djematene's note 178](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/178_MOTS_BINAIRES_CODE7.md).

A related fact holds for equal-size subsets with the same syndrome under $S$. Take $t$ to be the difference of their indicators. Here $s=0$, so $p,q$ are integral. Since $`p_i+q_i\in\{0,1,-1\}`$, we have $`p_iq_i\le0`$ everywhere. Orthogonality forces disjoint supports. In particular the two exchanges represented by $p$ and $q$ can be made separately, preserving the size and the syndrome.

## One zero and 98 signs

Take $`x\in K_0`$ of the asserted shape, lifted to integers, with zero at $i$. The sum on the fourteen neighbors of $i$ is divisible by seven and even. If they all have the same sign, negate $x$ if necessary to make them positive. Then $`(x-Se_i)/2`$ is a binary kernel word supported outside the closed neighborhood of $i$. The preceding result makes it zero.

The remaining case has seven positive and seven negative neighbors. Write $`\sum_j x_j=14m`$ with $`m\ge0`$ after a possible negation. The vectors

```math
u=(A-3I)x/7,\qquad v=(A+4I)x/7=u+x
```

are integral. They vanish at $i$ and have entries of magnitude at most two. Their sums are $`22m,36m`$. Since $`(A+4I)(A-3I)=2J`$, we get

```math
(A+4I)u=4m\mathbf1,\qquad
u^\mathsf T v=8m^2,\qquad
u^\mathsf T u+v^\mathsf T v=98+16m^2.
```

On the 84 exterior sites $u$ is odd, hence equal to a sign. Its sum there is $`22m-4m=18m`$, so $`m\le4`$. The vector $v$ is odd precisely on the fourteen neighbors of $i$. The inequality $`k^2\ge2k-[k\text{ odd}]`$ for integers gives

```math
98+16m^2\ge84+72m-14.
```

This fails for all four positive possibilities. At $m=0$ the square of $v$ is at most 14, so it consists of fourteen signs on the neighborhood and zeros elsewhere. But $`Av=3v`$, impossible because each neighbor has only its unique mate inside that neighborhood. This finishes the proof. Every claimed column indeed lies in $`C\subseteq K_0`$.

## Consequences for inclusions and symmetry

Every linear space $`W`$ with $`C\subseteq W\subseteq K_0`$ has exactly these signed words. In particular any self-orthogonal extension of $C$ inside $`\mathbf1^\perp`$ determines the labeled graph. Choose the sign giving fourteen positive entries in each column.

More generally, let $`C'`$ come from a second graph and suppose a monomial map sends $C$ into a self-orthogonal extension of $`C'`$ inside $`\mathbf1^\perp`$. After relabeling, the map is diagonal. The squares of its diagonal entries are equal since they are perpendicular to all column squares $`\mathbf1-e_i`$, spanning $`\mathbf1^\perp`$. Remove a global scalar to obtain a sign matrix $D$. By the signed-word theorem, $`DS=S'D'`$ for another diagonal sign matrix $`D'`$. Symmetry and nonzero off-diagonal entries force $`D'=\pm D`$. Now $`S'=\pm DSD`$, and $`S'\mathbf1=-70\mathbf1`$. The restricted eigenvalues of $S$ are $`\pm7`$. Hence the sign is positive and $`D\mathbf1`$ is constant. The graphs agree after the relabeling.

This is a restriction on possible codes. It does not establish existence or nonexistence of the graph.
