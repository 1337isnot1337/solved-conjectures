# Borel non-domination suffices for the increasing union problem

**A related closure result.** [Theorems 1.1 and 1.2(b) in the paper organized by Konstantin Slutsky](https://hexagonmath.org/pdf/2612.00062v1#page=2) give Borel amenability for increasing unions of Borel amenable countable equivalence relations. The resulting hyperfiniteness on a conull Borel set for each probability measure allows that set to depend on the measure. The target here is hyperfiniteness on the whole space. [The attribution on page 1](https://hexagonmath.org/pdf/2612.00062v1#page=1) credits the AI agents with the results and exposition.

Research draft for https://github.com/1337isnot1337/solved-conjectures/issues/3043 . OpenAI Codex, 27 December 2026. The full union problem remains open in this draft.

Suppose a Borel equivalence relation on a standard Borel space is an increasing union of hyperfinite Borel equivalence relations. Boykin and Jackson showed that Borel boundedness suffices to make the union hyperfinite. The argument below only asks for a function that exceeds a prescribed bound infinitely often. Previous merges survive the stages at which the bound is missed.

The problem is https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-union-problem-for-hyperfinite-borel-equivalence-relations , stated as Problem 2.12 in Gao and Xiao, https://arxiv.org/pdf/2404.17516v3#page=7 . See Boykin and Jackson, https://doi.org/10.1090/conm/425/08121 , and Coskey and Schneider, https://arxiv.org/pdf/1103.2312v4#page=2 , Theorem 1.3. The property below is their Definition 4.6, https://arxiv.org/pdf/1103.2312v4#page=13 .

## Statement

Use the nonnegative integers for sequence coordinates. A finite Borel equivalence relation means one whose classes are finite, without a uniform size bound. A relation is hyperfinite if it is an increasing union of finite Borel equivalence relations.

Write $E$ for a countable Borel equivalence relation on a standard Borel space $X$. A Borel map from $X$ to sequences of natural numbers is **coherent** if whenever $x E y$ the sequences assigned to $x$ and $y$ agree at all sufficiently large coordinates. The cutoff may depend on the pair.

Property $`\mathfrak d`$ of Coskey and Schneider says the following. Given any Borel assignment of a sequence of functions from the natural numbers to the natural numbers, whose range as a set is the same at related points, there is a coherent Borel map $h$ such that $h_x$ exceeds each function on the list at $x$ infinitely often. Different functions may have different sets of successful coordinates.

**Theorem.** Suppose

```math
E = \bigcup_{k\ge 1} E_k,\qquad E_k\subseteq E_{k+1},\qquad
E_k = \bigcup_{j\ge 0} R_{k,j},\qquad R_{k,j}\subseteq R_{k,j+1},
```

where all the $R_{k,j}$ are finite Borel equivalence relations on $X$. Then $E$ is hyperfinite if and only if $E$ has property $`\mathfrak d`$.

In fact the displayed array of finite relations determines a single explicit Borel function $b$ from $X$ to sequences of natural numbers such that it suffices to find one coherent Borel map $h$ with

```math
h_x(n) > b_x(n)\quad\text{for infinitely many }n
```

at **one point of each** $E$-class. No choice of those points is needed.

## A threshold that accounts for earlier choices

For $n\ge 0$ let $G_n$ consist of the diagonal and all pairs in some $R_{i,j}$ with $1\le i\le n$ and $0\le j\le n$. Let $B_n(x)$ be the set reachable from $x$ in at most $n+1$ steps of $G_n$. Each ball is finite, since each step has only finitely many choices. The balls increase with $n$.

Let $f_x(n)$ be the least integer $q\ge n+1$ such that for every $1\le k\le n+1$,

```math
B_n(x)\cap [x]_{E_k}\subseteq [x]_{R_{k,q}}.
```

This minimum exists by finiteness and the row exhaustions. It is nondecreasing in $n$. All these tests are Borel. Indeed, the finite paths can be enumerated by the Lusin–Novikov theorem, and a violation of a proposed bound has a witness on such a list. Define

```math
b_x(n)=f_x(f_x(n)).
```

Property $`\mathfrak d`$ supplies a coherent $h$ exceeding this function infinitely often at every $x$. To see this, use Lusin–Novikov to enumerate each $E$-class by Borel functions, with repetitions permitted, and list the functions $b_y$ for all $y E x$. The range of that list is invariant. From now on suppose only that one point per class has infinitely many such successes.

## Turning occasional successes into useful steps

Put

```math
H_x(n)=\max\bigl(\{n+1\}\cup\{h_x(j):0\le j\le n\}\bigr),
\qquad m_k(x)=H_x^{\circ k}(k) \quad (k\ge 0).
```

The finite initial discrepancies between $h_x$ and $h_y$ are eventually smaller than $n+1$, so $H$ is coherent. Each $H_x$ is nondecreasing and strictly exceeds the identity. We have $m_0=0$ and

```math
m_{k+1}(x)\ge H_x(m_k(x))>m_k(x).
```

Crucially, $m_k(x)$ depends only on the tail of $H_x$ starting at $k$.

Fix a point $x$ at which the strict inequality for $h_x$ holds infinitely often. Call such a point successful and omit its subscript. There are infinitely many indices $k\ge 1$ for which

```math
m_k>f(m_{k-1}).
```

Indeed, for every $n$ with $h(n)>f(f(n))$, take the unique $k$ such that $m_{k-1}\le n\lt m_k$. If both the step at $k$ and the one at $k+1$ failed the displayed strict inequality, then

```math
h(n)\le H(n)\le H(m_k)\le m_{k+1}
\le f(m_k)\le f(f(m_{k-1}))\le f(f(n)),
```

a contradiction. Each interval contains only finitely many $n$.

## Merging through representatives

Fix a Borel linear order on $X$. Start with equality $F_0$ and $s_0(x)=x$. Inductively $s_{k-1}$ is a Borel selector for the finite equivalence relation $F_{k-1}$. For $k\ge 1$ define

```math
x F_k y
\quad\Longleftrightarrow\quad
\begin{cases}
H_x(j)=H_y(j) & \text{for every }j\ge k,
\\ s_{k-1}(x)\ R_{k,m_k(x)}\ s_{k-1}(y).
\end{cases}
```

The first condition fixes the column $m_k$ on each of its classes. There the second condition is the pullback of an equivalence relation. Its classes are finite because a selector of a finite relation has finite fibers. Thus $F_k$ is a finite Borel equivalence relation. Points already together have equal previous selectors and agree on this shorter tail, so $F_{k-1}\subseteq F_k$. Also $F_k\subseteq E_k$ by induction, since each previous selector stays in the class of its argument.

Take $s_k(x)$ to be the least of the **previous representatives** $s_{k-1}(z)$ over $z F_k x$. This is a Borel selector, by finite enumeration. It belongs to the new class and satisfies

```math
s_{k-1}(x)\ R_{k,m_k(x)}\ s_k(x).
```

This last property explains why the minimum is taken among previous representatives. In particular, the trajectory from $x$ to $s_{k-1}(x)$ consists of just $k-1$ row steps.

## Exhaustion

Fix a successful $x$ and any $y E x$. Choose $a,b$ with $x R_{a,b} y$. For every sufficiently large $k$, we have $k>a$, the two $H$ tails agree from $k-1$ on, and

```math
n=m_{k-1}(x)=m_{k-1}(y)\ge \max(a,b,k-1).
```

Both previous representatives lie in $B_n(x)$. The path to $s_{k-1}(x)$ has length $k-1$. For the path to $s_{k-1}(y)$ first go from $x$ to $y$, then follow the $k-1$ steps from $y$. All row and column indices on the paths are at most $n$, since the columns increase along each trajectory. Both representatives lie in the $E_k$-class of $x$.

Choose such a $k$ with $m_k(x)>f_x(n)$. The defining inclusion for $f_x(n)$ now puts both previous representatives in the $R_{k,m_k(x)}$-class of $x$. The tails agree, so $x F_k y$. Hence the increasing union of the $F_k$ contains the entire class of each successful $x$. There is one in every class, proving that the union equals $E$.

Conversely, if $E$ has an increasing exhaustion by finite Borel equivalence relations $P_n$, write $u_{z,i}$ for function $i$ on the prescribed list at $z$. Then

```math
h_x(n)=1+\max\{u_{z,i}(n):z P_n x,\ 0\le i\le n\}
```

is Borel and coherent, and it eventually exceeds every function listed at $x$. This proves the converse.

## What is still needed

The proof converts a non-domination witness into a finite-class exhaustion. It does not construct the coherent witness from the double array of finite relations alone. In particular, witnesses for individual rows may each have different cutoffs for the same pair. The full union problem asks for the conclusion without an extra hypothesis. No strict separation between Borel boundedness and Borel non-domination is asserted.
