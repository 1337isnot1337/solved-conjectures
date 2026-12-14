# Two parts and the changes of scale

We study maximal triangle-free graphs. With [the problem's notation](CORE.md), write

```math
 S=n-T_2(n,c),\qquad L=\log_2 n,\qquad
 m=\lfloor 2cL\rfloor,\quad f=2cL-m,\quad u=2^m .
```

Thus $`S`$ is the largest possible number of vertices with no twin. Put $`t(n)=\lfloor n^2/4\rfloor`$.

**Theorem.** For fixed $`0\le c\le1`$ the following statements hold as $`n\to\infty`$.

* At $`c=0`$ we have $`S=0`$ for large $`n`$. At $`c=1`$ we have $`S=n`$ for large $`n`$.
* For $`0<c\le1/4`$,

```math
            S/u=1+\min\{1,fn/(2u^2)\}+o(1).                \tag{1}
```

* For $`1/4<c<1/2`$, put $`k=m+1`$ and $`j=\max\{0,t(n)-t(n-k)-k-\lfloor cnL\rfloor\}`$. Then

```math
                        S/u=1+2^{-j}+o(1).                 \tag{2}
```

* At $`c=1/2`$,

```math
              S-n/2=\min\{\sqrt{fn/2},u-n/2\}+o(\sqrt n).  \tag{3}
```

* For $`1/2<c\le3/4`$,

```math
                     S-n/2\sim\sqrt{(c-1/2)nL}.            \tag{4}
```

* For $`3/4<c<1`$ let $`R_n=(S-n/2)/n^{2c-1}`$. If $`2c`$ is rational write it in lowest terms as $`a/b`$. If irrational set $`1/a=0`$. Then

```math
          \liminf_{n\to\infty}R_n=2^{-1+1/a},\qquad
          \limsup_{n\to\infty}R_n=2.                       \tag{5}
```

In particular $`S/n\to\lfloor 2c\rfloor/2`$ on the entire closed interval. We prove the upper estimates here. The [constructions](BINARY.md) give the matching lower estimates.

## 1. Two large independent sets

Take a graph with deficit $`D\le cnL`$. Call a vertex low if its degree is below $`n/2-n/L^3`$. There are $`O(L^4)`$ low vertices. Indeed deleting $`h=\lceil 3L^4\rceil`$ of them would imply by Mantel's theorem that

```math
           D\ge hn/L^3-h^2/4-O(1)>nL.
```

The remaining graph is bipartite since its minimum degree exceeds two fifths of its order. To recall the argument, a shortest odd cycle would be induced and have length $`g\ge5`$. A vertex off it has at most two neighbors on it. Three or more give cyclic gaps of lengths at least two, with an odd gap of length at most $`g-4`$, producing a shorter odd cycle. Thus summing degrees over the cycle gives at most twice the order, a contradiction.

Write $`A,B`$ for the two independent sets and $`Z`$ for the low vertices. Initially both sides have size $`n/2+O(\sqrt n L^2)`$. This follows from $`|A||B|\ge e(G)-n|Z|`$. Each vertex of $`Z`$ having neighbors in both sides has at most $`n/L^3+O(\sqrt n L^2)`$ neighbors on either side. Indeed a neighbor on the opposite side is high and must avoid all these neighbors by triangle-freeness. Such vertices have degree $`o(n)`$ and number $`O(L)`$ by the same deletion bound.

While a vertex of $`Z`$ with neighbors on both sides has at most $`L^4`$ neighbors on one of them, move those neighbors into $`Z`$. Each moved vertex has neighbors on at most one remaining side, so there are only $`O(L)`$ steps. Now $`\ell=|Z|=O(L^5)`$. Write $`Z_A,Z_B,M,Z_0`$ for the vertices of $`Z`$ meeting just $`A`$, just $`B`$, both, and neither, respectively. Let $`q=|M|=O(L)`$ and $`q_0=|Z_0|`$.

For $`v\in A`$ count its misses in $`Z_A`$. Let $`p_A`$ be their minimum over $`A`$ and $`P_A`$ their average. Use analogous notation for $`B`$. Put $`\Delta=(|A|-|B|)/2`$ and let $`C`$ count missing pairs between $`A`$ and $`B`$. We have

```math
 \begin{aligned}
 D\ \ge\ &\frac n2(P_A+P_B+q+q_0)
          +(1-1/L)\Delta^2
 \\ & +(1-O(L^{-3}))C-O(L^{12}).
 \end{aligned} \tag{6}
```

Indeed for $`z\in M`$ its two neighbor sets form a rectangle of missing pairs. If their sizes are $`a_z,b_z`$ then $`a_z b_z\le C`$, and each exceeds $`L^4`$. Thus $`\sum_{z\in M}(a_z+b_z)=O(C/L^3)`$. The remaining edges incident to $`Z`$ number at most

```math
                |A|(|Z_A|-P_A)+|B|(|Z_B|-P_B)+\ell^2 .
```

Use $`|A||B|=(n-\ell)^2/4-\Delta^2`$ and absorb $`\ell|\Delta|`$ into $`\Delta^2/L+O(L\ell^2)`$ to obtain (6).

## 2. Counting the single vertices

Let $`s_A,s_B`$ count single vertices on the respective sides. We claim

```math
               s_A\le2^{p_A+q},\qquad s_B\le2^{p_B+q}.       \tag{7}
```

Moreover at most $`2^{p_A}`$ single vertices in $`A`$ avoid $`M`$, and similarly in $`B`$. To see this choose $`v_0\in A`$ with the minimum number of misses in $`Z_A`$. For a vertex $`v\in A`$ record membership of its neighbors on

```math
                  (Z_A\setminus N(v_0))\cup M .
```

This determines all neighbors on $`Z`$. Indeed a vertex of $`Z_A\cap N(v_0)`$ fails to be a neighbor exactly when it has a common neighbor with $`v`$. That common neighbor has to lie among the recorded neighbors since $`A`$ is independent, the candidate has no neighbor on $`B`$ and $`N(v_0)`$ is independent. Next a cross pair is missing exactly when its endpoints have a common neighbor on $`Z`$, by saturation and triangle-freeness. This determines the whole neighborhood. The same argument works in $`B`$.

In particular $`s_A+s_B\le S`$ in an extremizing graph with $`S-s_A-s_B\le\ell`$. From (6),

```math
       p_A+p_B+q+q_0\le m+f+O(L^{12}/n),\qquad
       |\Delta|=O(\sqrt{nL}).                              \tag{8}
```

Suppose $`0<c<1/2`$ and both $`s_A,s_B`$ are at least $`\varepsilon u`$ for some fixed $`\varepsilon>0`$. Then (7)–(8) force $`p_A,p_B=O_\varepsilon(1)`$ and $`q=m+O_\varepsilon(1)`$. Among the two sets of single vertices there are at most $`2^{p_A+p_B}3^q=o(u^2)`$ pairs with disjoint records on $`M`$. All other pairs are missing. Consequently

```math
                           C\ge s_A s_B-o(u^2).              \tag{9}
```

## 3. Up to a quarter

For $`0<c\le1/4`$ start with the case of two sides of size at least $`\varepsilon u`$ in singles. By (9), $`C`$ exceeds any fixed power of $`L`$ for large $`n`$. Thus (6) gives $`p_A+p_B+q\le m`$ even when $`f`$ is very close to one. If the sum is smaller, each side contributes at most $`u/2`$ by (7). At equality each side contributes at most $`u`$, and (6) and (9) give

```math
       \frac{s_A s_B}{u^2}\le \frac{fn}{2u^2}+o(1)
```

whenever the right side without the error is at most one. For $`0\le x,y\le1`$ use $`x+y\le1+xy`$ to obtain the upper estimate in (1).

If one side contributes $`o(u)`$, the other has at most $`u`$ unless $`m+1`$ bits are allowed in (8). Then $`f=1-o(1)`$ and $`fn/(2u^2)>1`$ eventually, even at $`c=1/4`$ since $`u^2=n2^{-2f}`$ there. The bound $`2u`$ suffices. These cases exhaust all subsequences by passing to limits of the bounded ratios $`s_A/u,s_B/u`$.

## 4. Between a quarter and a half

Now $`1/4<c<1/2`$, so (9) would contradict $`C=O(nL)`$. Label the sides so that $`s_A\ge s_B`$. Thus $`s_B=o(u)`$. It suffices to consider subsequences with $`s_A\ge(1+\varepsilon)u`$ for some fixed $`\varepsilon>0`$. In that case $`p_A+q\ge k=m+1`$ and (6) implies

```math
                 P_B=O(L^{12}/n),\qquad C=O(L^{12}).
```

The set $`A'=A\cup Z_B`$ is independent. Indeed every two vertices of $`Z_B`$ have a common neighbor in $`B`$, since the total number of their misses in $`B`$ is $`O(L^{12})`$. The graph $`H=G-A'`$ has $`O(L^{14})`$ edges. Edges within $`Z`$ already satisfy this, and every remaining edge from $`B`$ to $`Z`$ goes to $`M`$, costing at most $`qC`$ edges in total.

Let $`b`$ be the minimum vertex cover size of $`H`$, so the largest independent sets in $`H`$ have size $`|H|-b`$, where $`|H|`$ denotes its order. Each neighborhood from $`A'`$ is a maximal independent set in $`H`$, by saturation. There are at most $`2^b`$ such sets since a maximal independent set is determined by its intersection with a fixed minimum cover. Therefore $`b\ge k`$. For $`v\in A'`$ set $`h_v=|H|-b-\deg(v)\ge0`$. Counting edges gives

```math
                 D\ge t(n)-t(n-b)-e(H)+\sum_{v\in A'}h_v,   \tag{10}
```

since $`|A'|(|H|-b)\le t(n-b)`$. Now $`b\le\ell`$ and $`cnL<nk/2`$, so (10) forces $`b=k`$, $`e(H)\ge k+j`$ and $`\sum h_v=O(L^{14})`$. Apart from $`o(u)`$ exceptions the neighborhoods in question are **maximum** independent sets.

**Counting lemma.** A graph with $`e`$ edges and minimum cover size $`b`$ has at most $`2^{b-1}(1+2^{b-e})`$ maximum independent sets.

A matching with isolated vertices gives equality. Otherwise take a vertex of degree $`a\ge2`$. If maximum sets can contain this vertex, they leave maximum sets on removal of its closed neighborhood, where the minimum cover size is $`b-a`$. Thus at most $`2^{b-a}`$ sets contain it, by the elementary cover bound. If exclusion is impossible we are done. Otherwise deleting just this vertex gives cover size $`b-1`$ and $`e-a`$ edges. Apply induction there. With $`w=e-b\ge a-1`$ the required inequality after division by $`2^b`$ is

```math
                2^{-a}+\tfrac14(1+2^{a-1-w})
                      \le\tfrac12(1+2^{-w}).
```

The difference is $`(2^{a-2}-1)(2^{-a}-2^{-w-1})\ge0`$. This proves the lemma and, applied to $`H`$, the upper bound in (2).

## 5. From half to one

Assume $`1/2\le c<1`$ and $`S\ge n/2`$, since only an upper bound is at issue. Again let $`s_A\ge s_B`$. We have $`s_A\ge n/4-o(n)`$, and at most $`O(n/L^2)`$ vertices of $`A`$ meet $`M`$ by the support estimates in Section 1. Thus $`p_A\ge L-O(1)`$ by Section 2. Equations (7)–(8) give $`s_B=O(n^{2c-1})=o(n)`$. Repeating the argument with $`s_A\ge n/2-o(n)`$ gives

```math
          p_A\ge L-1-o(1),\qquad s_B\le 2^{m+f-p_A+o(1)}.   \tag{11}
```

At $`c=1/2`$ we have $`s_B=O(1)`$. If $`p_A+q<m`$, then $`s_A\le u/2\le n/2`$. If $`p_A+q>m`$, then (6) gives $`|\Delta|=O(L^6)`$. At equality, $`s_A\le u`$ and (6) gives $`\Delta^2\le fn/2+o(n)`$. Since $`s_A\le n/2+|\Delta|`$, these estimates prove the upper bound in (3).

For $`1/2<c\le3/4`$ we have $`s_B=O(\sqrt n)`$ and (6) and (11) yield $`\Delta^2\le(c-1/2+o(1))nL`$, proving the upper bound in (4).

Finally $`3/4<c<1`$ implies $`|\Delta|+\ell=o(n^{2c-1})`$. Equation (11) gives $`R_n\le2+o(1)`$. For upper bounds on the lower limit, write $`\gamma=2c`$, $`l=\lfloor L\rfloor`$ and $`z=L-l`$. Whenever $`z`$ stays away from zero and $`f`$ stays away from one, integrality in (8) and (11) gives $`p_A\ge l`$ and $`p_B+q\le m-l`$ for large $`n`$. Thus

```math
                       R_n\le 2^{z-f}+o(1).                \tag{12}
```

If $`\gamma=a/b`$ in lowest terms, take infinitely many $`l`$ with $`\{\gamma l\}=1-1/b`$. For $`n`$ nearest to $`2^{l+z_0}`$ with fixed $`0<z_0<1/a`$, the fractional part $`f`$ tends to $`1-1/b+\gamma z_0`$. Apply (12) and then let $`z_0`$ increase to $`1/a`$. This gives the claimed upper bound on the lower limit. For irrational $`\gamma`$ use density of $`\{\gamma l\}`$ modulo one. For every small fixed $`\varepsilon>0`$ take a sequence with $`\{\gamma l\}\to1-2\varepsilon`$ and $`z\to\varepsilon/\gamma`$. Equation (12) gives the desired bound on letting $`\varepsilon`$ decrease to zero.

At $`c=0`$ Mantel's equality case gives a balanced complete bipartite graph. At $`c=1`$ the upper bound $`S\le n`$ is immediate.
