# Explicit sparse components over every finite field

Let $q=p^f$ be a prime power, and put $`V_n=\{x\in\mathbb F_q[t]:\deg x<n\}`$ including zero. For each fixed integer $r\ge1$ there is a deterministic set $H$ containing zero with
```math
 |H\cap V_n|\ll_{q,r}n^{1+1/r}.
```
Its elements in $V_n$ can be listed in time polynomial in $n$. Every $X\subseteq V_n$ of density $z$ satisfies
```math
 \frac{|X+(H\cap V_n)|}{q^n}
 \ \ge\ z+\frac{1-\cos(2\pi/p)}{16 f(r+2)}z(1-z). \tag{1}
```
Thus $H$ is an essential component. Indeed the right side is increasing in $z$, and taking $X=A\cap V_n$ and then lower limits gives a strict gain at each intermediate lower density.

For prime fields [Ge and Lê, Theorems 4 and 6](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=3) gave probabilistic examples at all fixed exponents greater than one and an explicit cubic bound. The difficulty they describe in [Section 5](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=14) is that future finite examples can introduce many *low*-degree elements. We control the degree with one extra coefficient, then use the [intervals in the integer construction](deterministic.md#placing-the-lists) to avoid paying for a separate full list at every dimension.

## A linear-size list

For each $d\ge1$ we need $O_p(d)$ vectors in $\mathbb F_p^d$ such that every nonzero linear functional is nonzero on at least a sixteenth of the list, counting repetitions. This is the usual positive-distance requirement for a linear code. Here are details using polynomial evaluation and a short inner code, to keep the algorithm self-contained.

Let $s\ge1$ be least with $p^s\ge2\lceil d/s\rceil$, let $K=\mathbb F_{p^s}$, and set $m=\lceil d/s\rceil$. We have $sp^s=O_p(d)$, since for $s>1$ minimality gives $p^s<2p\lceil d/(s-1)\rceil$ and $s\le d$. Use a fixed ordered basis for $K$ over $\mathbb F_p$. One may find a defining irreducible polynomial by enumerating monic polynomials and trial division, in polynomial time in $d$ for fixed $p$.

Choose a list of $L=8\lceil\log_2|K|\rceil$ linear forms $b:K\to\mathbb F_p$ by the greedy rule in the [integer proof](deterministic.md#a-finite-list-of-shifts). Give each nonzero $w\in K$ weight $2^{-g_w}$, where $g_w$ counts previous choices with $b(w)\ne0$. At each step minimize the sum of updated weights over all $p^s$ candidate forms, with fixed tie breaking. Each nonzero $w$ succeeds for proportion $1-1/p\ge1/2$ of the forms, so the potential contracts by a factor at most $3/4$. At the end it is at most $|K|(3/4)^L\le2^{-L/8}$. Thus each $w$ succeeds on at least $L/8$ choices.

For $c\in\mathbb F_p^d$, pad with zeros to length $ms$ and use successive groups of $s$ coordinates as the coefficients of a polynomial $F_c$ over $K$ of degree less than $m$. For each $a\in K$ and each listed $b$ put in our list the vector representing the linear form
```math
 c\longmapsto b(F_c(a))
```
under the dot product. If $c\ne0$ then $F_c$ is nonzero. It has fewer than $m$ roots, so at least half the $a$ give a nonzero evaluation. At least an eighth of the corresponding $b$ then give a nonzero answer. This proves the required proportion. There are $p^sL=O_p(d)$ vectors, computed by evaluating on the standard basis.

## Fixing the height

Identify $\mathbb F_q$ with $\mathbb F_p^f$ using a fixed basis. For every marked interval $[a,b)$ in the [integer proof](deterministic.md#placing-the-lists), take the list above in dimension $f(b-a)$ and group its entries into $b-a$ field coordinates $v_j$. Put in $H$ all
```math
 t^b+\sum_{j=a}^{b-1} v_{j-a}t^j .
```
Also put in zero and every $e t^j$ with $e$ a basis element of $\mathbb F_q$ over $\mathbb F_p$ and $j\ge0$. Each marked element has degree exactly $b$. Thus only $b<n$ can matter for $V_n$. The total marked length bound from the integer proof gives the claimed count and the algorithm terminates after polynomially many operations.

For $n\ge1$ partition $[0,n-1)$ into at most $r+1$ marks as in that proof. Append the single position $n-1$ with its $f$ basis shifts. Choose one interval uniformly, then a shift uniformly in its list. All shifts lie in $H\cap V_n$.

Every nontrivial additive character of $V_n$ is $\exp(2\pi i\lambda(x)/p)$ for a nonzero $\mathbb F_p$-linear form $\lambda$. Consider the **highest** position on which $\lambda$ is nonzero. If in a mark $[a,b)$, the extra term $t^b$ is invisible to $\lambda$ and the vector list gives a nonzero value at least a sixteenth of the time within this mark. If in the last position, at least one of its $f$ basis shifts works. Each nonzero value contributes at least $1-\cos(2\pi/p)$ to one minus the real part of the character. Averaging gives a gap at least the coefficient in (1). The [Fourier argument](deterministic.md#passing-to-initial-intervals) there uses only orthogonality of the characters of a finite abelian group. Applying it here proves (1).
