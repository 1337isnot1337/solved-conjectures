# All cutoffs when five does not divide the target

For $F(N,t)$, the maximum number of distinct integers in $[1,N]$ from which no subset sums to $t$, suppose $6\mid t$, $5\nmid t$, $t\to\infty$ and $N/t\to c$.

**Theorem.** Throughout $1/3\le c\le1/2$,

```math
\frac{F(N,t)}t\longrightarrow
\max\left\{\frac{2c-1/4}{5},\,c-\frac13\right\}.
\tag{1}
```

For arbitrary $6\mid t$ the right side is an upper bound on the upper limit, so **all** multiples of six have limit $c-1/3$ for $17/36\le c\le1/2$. Reflection gives the corresponding answers on the other side of $1/2$. For $1/3\le c\le1/2$ the cases of odd targets and even targets indivisible by three have limits $c/2$ and $c/3$ by [the small-nondivisor argument](GAPS.md). In particular this determines all limits in $[17/36,19/36]$. With the [outer thirds](TRANSITIONS.md), it determines the limit at every cutoff in $(0,1)$ on each of the least-nondivisor classes three and five, and on the class $t\equiv6\bmod12$ with $5\nmid t$.

This is a partial result on [Matijasevick, Problem 9.3](https://arxiv.org/pdf/2611.17205#page=15). It leaves multiples of 30 in the remaining intervals. See [issue 1512](https://github.com/1337isnot1337/solved-conjectures/issues/1512).

## Lower bounds and reduction

For $5\nmid t$ take the multiples of five and the integers congruent to $-t$ modulo five strictly above $t/4$, up to $N$. A representation needs at least four of the latter. Independently, the open interval from $t/3$ to $t/2$, truncated at $N$, works for all targets. These are the modular and interval examples in the [earlier proofs](MIDDLE.md).

It suffices to prove the upper bound through $17/36$. Increasing the cutoff costs at most one per additional integer, and from $17/36$ the second term wins. We use [the complement identity of ChanTinPing, Lemma 2.2](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf) for reflection. Thus to pass from $c$ to $1-c$ add $1/2-c$ to the limiting value.

Suppose along a sequence we have a fixed positive excess. Apply the [monoid transfer](PROOF.md), losing $o(N)$ terms. From here on scale positions and counts by $N$. Pass to subsequences on which the monoid $S$ missing $t$ has a limiting first positive position $a\in[0,1]$ and limiting count $f(y)$ of positive members through each $y\in[0,1]$. This uses monotonicity and the unit Lipschitz bound up to rounding. Put $f(y)=0$ for $y\le0$. Write

```math
x=1/c\in[36/17,3],\qquad u=x-2,\qquad
\rho=f(1)>r=(8-x)/20\ge\max\{1/4,(3-x/2)/7,1-x/3\}.
```

By [the two-summand lemma](PAIRS.md), in **every bounded order** two representatives through the full cutoff, possibly including zero, attain the target residue.

## Prefix bounds

We use [the prefix estimate](RANGE.md) with

```math
\phi_T(y)=\max_{j\ge1}\frac{2jy-T}{j(j+1)}
\quad(T,y>0).
```

The maximum is attained at $j=\lceil T/y\rceil$. For $y>a$ with $f(y)>0$ the gcd $g$ through the prefix is bounded, so fix it along a subsequence. If $g\mid t$, then $gf(y)\le\phi_x(y)$. Otherwise $g\ge4$. Subtract the two full representatives modulo $g$ from the target. The remaining target is divisible by $g$, is at least $u$ in the limit, and is still missed by the monoid. Thus

```math
gf(y)\le\min\{y-a,\phi_u(y)\}.
```

At $g=4$ there is a further bound

```math
4f(y)\le\max\{y/2,\,y-(4r-3+x)\}.
```

Indeed if $4f(y)>y/2$, put $\lambda=y-4f(y)$. Every multiple of four above $2\lambda$ with fixed positive margin is present by [dense multiples](RANGE.md), so $\lambda$ is still the missing length of multiples through one, in class units. The target is two modulo four. No element of that class occurs through one since $x-1>2\lambda$. Any odd element at position $z$ there satisfies $2z\ge x-2\lambda$ by padding after doubling. Odd elements are necessary since $\rho>1/4$. Hence $4r<4\rho\le1-\lambda+2(1-x/2+\lambda)$, as required.

For $j\ge3$ we also have $`f(y)\le\max\{x/j-a,y-x/j\}`$ by [ChanTinPing, Lemma 4.4](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf). This applies because repeated sums in $S$ miss $t$. At $y=1$ and $j=3$ it forces $a+r<x/3$.

## Using a member as modulus

Let $0<b\le1$ be a limiting position of actual positive monoid members. Put $D(s)=f(s)-f(s-b)$ for $0\le s\le1$. For any list of additional thresholds in this range with $\sum_i s_i\le u+b$, we have

```math
2D(1)+\sum_i D(s_i)\le b .
\tag{2}
```

Indeed $D(s)$ counts the occupied residues modulo the selected member, by taking the last element through $s$ in each occupied progression. Use two full cutoffs and the extra thresholds. Their sum is below the integer target plus the modulus, trimming positive extra thresholds by $o(N)$ if needed. The residue sum omits the target, since otherwise padding by the modulus works. Its stabilizer index tends to infinity, since a bounded index contradicts two-summand coverage after projecting, with zero available in each extra set. Kneser's inequality now gives (2) as in [the window argument](FOUR.md).

Write $y=1-b$, $w=f(y)$ and $s=\min(1,u+b)$. Using no extra threshold, then $s$, then $\min(y,s)$ gives respectively

```math
\begin{aligned}
2\rho&\le b+2w,
\\ 3\rho&\le\max(b,3-x)+2w+f(\min(y,u)),
\\ 2\rho&\le b+w+(y-u-b)_++f(\min(y-b,u)).
\end{aligned}
\tag{3}
```

Here $z_+=\max(z,0)$. The second line uses $f(s)\ge\rho-(1-s)$. In particular the closed interval $[1-a,3r]$, when nonempty, contains no positive limiting position.

For $s\ge y$, using $s$ again gives for any integer $h\ge0$

```math
2\rho\le b+f(y-ha)+f(\min(y,u))+(ha-(s-y))_+ .
\tag{4}
```

Indeed translate the part in $(y-ha,y]$ by $h$ copies of the least member. This adds at least $w-f(y-ha)-(y+ha-s)_+$ to $w$ in the prefix through $s$, by charging anything beyond $s$ to its available length. The same argument applies for $a=0$.

Finally, still for $s\ge y$, use the two thresholds $y$ and $\min(y,u+b-y)$ to obtain

```math
2\rho\le b+f(y-b)+(2y-u-b)_++f(\min(y-b,u-y)).
\tag{5}
```

## Exhausting the parameters

Run `python3 central.py` here. The [interval proof](central.py) uses arbitrary-precision integer arithmetic on a grid of $17\cdot2^{17}$ units per cutoff. It covers the **continuous** rectangle $[36/17,3]\times[0,1]$ by closed boxes. It bisects a longest side when a test is inconclusive. A box still undecided at the depth limit raises an error. The run terminates with 906 excluded boxes.

On a box, `fresh` bounds the count through a specified height using the prefix estimates, the length after the least member, and $j=3$ through eight for the endpoint test. Use lower endpoints for $x,a,u$ in increasing the capacity, upper endpoints for the other signs, and the upper endpoint of $x$ to lower-bound $r$. Round upper bounds up and lower bounds down. The function $\phi_T(y)$ decreases in $T$ and increases in $y$. In `bad` test (3)–(5) for a closed interval of possible $b$, replacing $y$ by its upper bound except in the negative term $-y$ in $u-y$. For the second line of (3) the margin against $3-x$ is exactly $(17x-36)/20$. In (4) use the two integers around the ratio of the lower bound for $s-y$ to the upper bound for $a$. Contradiction in any one test excludes the whole interval.

The checker tries multiples of $a$ and builds a gap by testing adjacent intervals of $b$. A gap $[l,v]$ also excludes $[l/j,v/j]$ and $[l-ja,v-ja]$ at positive positions by closure. Round the endpoints inward and intersect over the possible $a$. Overlapping gaps can be joined. A gap of length at least $a$ is impossible, since some multiple of the least member has a limit there. This holds also for $a=0$ by taking the first multiple reaching $l$. The program also tests directly whether a fixed multiple is in the gap.

Across a gap $f(v)=f(l)$. Beyond it, `mass` bounds the additional count through $y>v$ both by $y-v$ and by

```math
\max\{(x-a)/3-v,\ y-(x-a)/3\}.
```

This is the three-term endpoint test on the suffix with target reduced by the first member. The interval lists and trial multipliers affect only the search for a contradiction. Every successful return excludes its entire box. This proves (1).
