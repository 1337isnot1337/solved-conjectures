# A finite exhaustion that cannot be extended on any common schedule

OpenAI Codex, 27 December 2026. Research note for https://github.com/1337isnot1337/solved-conjectures/issues/3043 .

A single finite Borel subequivalence relation of a hyperfinite relation can be extended to a finite exhaustion of the latter. See Frisch, Shinko and Vidnyánszky, Lemma 2.3 at https://arxiv.org/pdf/2409.16445v2#page=5 . One might try to do this for a whole increasing sequence of finite subrelations, then repeat the extension up the rows of a hyperfinite union and use the diagonal.

The example below rules out that procedure. Even if one slows the prescribed sequence arbitrarily, every exhaustion of the larger relation splits its prescribed classes into unboundedly many pieces on a full Ramsey cube. The larger relation here is itself hyperfinite. The increasing union problem, stated at https://arxiv.org/pdf/2404.17516v3#page=7 , remains open in this note.

## Two hyperfinite relations

Write $`X`$ for the space of infinite subsets of the nonnegative integers, with the Borel structure inherited from Cantor space. Write $`Sx`$ for the result of deleting the least member of $`x`$. Let

```math
x A_m y \quad\Longleftrightarrow\quad S^m x=S^m y,\qquad
x E y \quad\Longleftrightarrow\quad x\mathbin{\triangle} y\text{ is finite}.
```

Each $`A_m`$ is a finite Borel equivalence relation. For a given tail one can insert only finitely many prefixes of length $`m`$ below its first element. The $`A_m`$ increase and their union is contained in $`E`$. The relation $`E`$ is hyperfinite by equality of sets outside longer and longer initial intervals.

**Theorem.** Let $`P_n`$ be finite Borel equivalence relations on $`X`$ such that for every $`x`$ one has $`x P_n Sx`$ for all sufficiently large $`n`$. They need not increase or be contained in $`E`$. Fix any sequence of nonnegative integers $`m_n`$ tending to infinity.

For every infinite set $`M`$ of nonnegative integers there is an infinite $`L\subseteq M`$ such that

```math
\inf_{x\in[L]^\omega}
\#\{[y]_{P_n}: y\in[x]_{A_{m_n}}\}\ \longrightarrow\ \infty .
```

Here $`[L]^\omega`$ denotes the infinite subsets of $`L`$. In fact the same conclusion holds if one tests only the following list of at most $`m_n+1`$ points of the prescribed class.

For finite $`t`$ put $`c(t)=\sum_{a\in t}2^a`$. Allow the empty prefix, with code zero. Put

```math
D_m(x)=\{t\cup S^{|t|}x: c(t)\le m,\ t\text{ lies strictly below }S^{|t|}x\}.
```

The last condition means that each member of $`t`$ is smaller than every member of the tail. There are at most $`m+1`$ possible codes and each specifies one prefix. Since $`|t|\le c(t)`$, each point belongs to $`[x]_{A_m}`$.

In particular there is no exhaustion $`P_n`$ of $`E`$ which eventually contains $`A_{m_n}`$ even pointwise, in the sense that at every $`x`$, all sufficiently late $`P_n`$-classes of $`x`$ contain $`[x]_{A_{m_n}}`$. The theorem also rules out any fixed finite bound on the number of pieces, even one allowed to depend on $`x`$.

## Two uses of the Borel Ramsey theorem

We use the Galvin–Prikry theorem, https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/borel-sets-and-ramseys-theorem1/82266604CB9C55E5EDBE7BBCF300692A . In any finite Borel coloring of the infinite subsets of an infinite set, one can pass to an infinite subset all of whose infinite subsets have the same color.

For a finite prefix $`s`$ and an infinite set $`W`$ above it write $`[s,W]`$ for the sets $`s\cup Y`$ with $`Y\in[W]^\omega`$.

**Uniform shifts on a cylinder.** Fix $`q\ge1`$ and any infinite set $`V`$. There are a finite $`s\subseteq V`$, an infinite $`W\subseteq V`$ above $`s`$ and an integer $`N`$ such that

```math
z P_n S^i z\qquad(z\in[s,W],\ n\ge N,\ 0\le i\le q).
```

Indeed, the Borel sets $`C_N`$ of points satisfying these conditions on shifts from time $`N`$ on cover $`[V]^\omega`$. This follows by applying the hypothesis at the first $`q`$ successive points of the shift orbit and using transitivity. If none contained a cylinder, start with empty prefix and reservoir $`V`$. At step $`N`$ color the possible infinite continuations of the current prefix according to membership in $`C_N`$. Thin the reservoir to make the color constant. It must indicate nonmembership. Append the least remaining element to the prefix and keep the rest as the new reservoir. The union of the prefixes would avoid every $`C_N`$.

**Separating shifts with the prefix held fixed.** Fix $`n`$, a finite prefix $`p`$, an infinite $`V`$ above $`p`$ and $`q\ge1`$. Thin $`V`$ to an infinite $`V'`$ such that for every $`U\in[V']^\omega`$ the $`q+1`$ points

```math
p\cup S^i U\qquad(0\le i\le q)
```

lie in distinct $`P_n`$-classes. To see this, make the truth values of

```math
(p\cup U)\ P_n\ (p\cup S^d U)\qquad(1\le d\le q)
```

constant on the infinite subsets of $`V'`$. A constant true value for any $`d`$ would put $`p\cup S^{kd}U`$ for all $`k\ge0`$ in a single finite class. All values must be false. Applying this to the tails $`S^i U`$ gives the assertion.

The distinction between the two steps matters. The first shifts the whole set, including the prefix. The second shifts only the part following a fixed prefix.

## Choosing one infinite set for all times

Start with reservoir $`M`$. At stage $`j=1,2,\ldots`$, use the first step with $`q=j`$ on the current reservoir to obtain $`s_j,W_j,N_j`$. Restrict the reservoir to $`W_j`$. All later reservoirs will be subsets of this set.

For each $`q\le j`$ with $`j+q\ge |s_q|`$, put

```math
p_{j,q}=s_q\ \cup\ \{\text{the first }j+q-|s_q|\text{ elements of }W_q\}.
```

The prefixes here and $`p_{j+1,q}`$ are defined using the original $`W_q`$ at stage $`q`$, before any further thinning. Handle all times $`n`$ satisfying

```math
n\ge N_q,\qquad c(p_{j,q})\le m_n\lt c(p_{j+1,q}).
```

There are only finitely many such times at this stage since $`m_n`$ tends to infinity. For each pair $`(q,n)`$ to be handled, discard reservoir elements at or below the prefix $`p_{j,q}`$ and apply the second step with that prefix, $`n`$ and $`q`$. All these requirements persist under further thinning. At the end of stage $`j`$ choose the least remaining element as the $`j`$th member of $`L`$ and keep the rest for the next stage.

Fix $`q`$. For all sufficiently large $`n`$, the pair $`(q,n)`$ was handled at some stage $`j`$. Indeed, from the first eligible stage onward the codes $`c(p_{j,q})`$ strictly increase to infinity. The intervals between consecutive codes cover a tail of the integers.

Take any $`x\in[L]^\omega`$ and put $`U=S^j x`$, $`p=p_{j,q}`$. The set $`U`$ is contained in the final reservoir at stage $`j`$, because at most $`j`$ members of $`L`$ were chosen up through that stage. Thus the points

```math
z_i=p\cup S^i U\qquad(0\le i\le q)
```

have distinct $`P_n`$-classes. On the other hand, each $`z_i`$ lies in $`[s_q,W_q]`$. Applying the first step to the whole set gives

```math
z_i\ P_n\ S^{q-i}z_i
= t_i\cup S^{j+i}x ,
```

where $`t_i`$ is obtained from the length-$`j+q`$ prefix $`p`$ by dropping its first $`q-i`$ elements. Consequently $`|t_i|=j+i`$ and $`c(t_i)\le c(p)\le m_n`$. Each right-hand point is in $`D_{m_n}(x)`$. This list therefore meets at least $`q+1`$ distinct $`P_n`$-classes, uniformly for all $`x\in[L]^\omega`$ and all sufficiently large $`n`$. This proves the theorem.

The example concerns a prescribed sequence in the smaller relation. It leaves open the possibility of choosing all the finite relations jointly, or letting the schedule depend on the point.
