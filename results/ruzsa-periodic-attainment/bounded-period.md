# A finite period bound for signed sums of residue classes

Use the primitive equation $`\sum_i a_i x_i=b`$ with $t\ge2$ nonzero coefficients and $`A=\max_i|a_i|`$. Free means that no solution exists in the selected set, including solutions with repetitions. Define the length of a periodic set to be the least $l$ such that its indicator has the identity on $\mathbb Z$

```math
 f(x)=\sum_{j=1}^{l}\epsilon_j 1_{x\equiv r_j\bmod m_j},
 \qquad \epsilon_j\in\{-1,1\}.
 \tag{5}
```

Allow repetitions and modulus one. The empty sum is allowed. Every periodic set has finite length by listing its members in one period. Length can be much smaller than period. A single residue class can have arbitrarily large period.

**Theorem B.** Given the equation and $L\ge1$, there is an explicit order $M_L$ with the following property. Every free set of length at most $L$ can be replaced by one of at least the same density with a representation (5) using at most $L$ terms and all $m_j$ dividing $M_L$. Consequently the supremum with this length bound is a computable rational maximum.

Here are sufficient parameters. They are deliberately generous. Set

```math
 \begin{aligned}
 J&=L^2+(L+1)^t,\qquad N=J+tL,\qquad H=(N+1)2^N,
 \\ D&=(L+1)!(1+tA+|b|)^{L+1},
 \\ P_0&=D+A+N,\qquad G=D+A+H+3.
 \end{aligned}
```

Let $`p_1,\ldots,p_J`$ be the first $J$ primes greater than $P_0$. Take

```math
 M_L=\prod_{p\le P_0}p^{LG}\prod_{i=1}^J p_i^L,
 \tag{6}
```

where the first product is over primes. The number of primes above $P_0$ is bounded by $J$, polynomial in $L$ for fixed $t$.

## 1. Local membership data

Fix a representation with $l\le L$ and put $`m=\mathop{\mathrm{lcm}}_j m_j`$. Use $m=1$ for the empty representation. The Chinese remainder theorem realizes $G_m$ as the product of the groups $G_{p^M}$ with $p^M$ exactly dividing $m$. We study a single prime. Write $`k_j=v_p(m_j)`$, so $`M=\max_j k_j`$.

The local data at $p$ consist of two lists of possible binary arrays.

* For one arbitrary $x$ record all bits $`1_{x\equiv r_j\bmod p^{k_j}}`$.
* For a tuple solving the equation modulo $p^M$ record the corresponding bits for all $t$ slots, one row per slot.

The global arrays are obtained by choosing one array in each corresponding local list and taking the coordinatewise minimum. This follows from the Chinese remainder theorem, including for solutions. The first list globally tells whether (5) is Boolean. For a Boolean representation the second tells whether a solution exists with each signed row sum equal to one. Losing global arrays cannot invalidate Booleanity or freeness.

Include $k_0=0$ and sort the **distinct** heights $`0,k_1,\ldots,k_l`$. A gap is the difference between two consecutive distinct heights. Varying a gap $g$ means shifting all heights at or above its upper endpoint by the same integer, keeping all other gaps fixed.

**Local lemma.** The two lists can be preserved, by a new choice of the residues at this prime, under either of these operations.

1. Change a gap from any value at least $G$ to any other such value.
2. For $p\gt P_0$, change any positive gap to any positive value or replace $p$ by any other prime greater than $P_0$.

We prove the lemma in [the local calculation](local-patterns.md). Preserving just the intersections of positive conditions on a single slot would be insufficient. One must account for negative conditions, the equation, and consistent choices of the same $r_j$ in different slots.

## 2. Density with signs

Among all free sets of length at most $L$ at least as dense as the given one, choose a representation with the **smallest** $m$. Primitivity permits the use of the least common multiple as a period, by [normalization](short-equations.md). If $m=1$ the conclusion holds. Otherwise fix a prime divisor of $m$. For a gap with upper endpoint $h$ define the tail

```math
 S_h=\sum_{j:k_j\ge h}\frac{\epsilon_j}{m_j}.
```

Suppose the gap is at least $G$, or the prime exceeds $P_0$. Then $S_h\ge0$. To see this, increase the gap by arbitrarily large integers $u$, using the local lemma. The terms below $h$ might have their local residues changed as well. There are only finitely many residue choices for those terms, so take a subsequence on which these lower terms are fixed. Write $f_0$ for their signed sum. Along this subsequence the new indicators $f_u$ differ from $f_0$ only on sets of density at most $`p^{-u}\sum_{k_j\ge h}1/m_j`$. Thus $f_0$ is Boolean, since any failure would recur on a set of fixed positive density. It is also free. Indeed, in a common period $`\|f_u-f_0\|_1\to0`$, and estimate (E) of [Theorem A](criterion.md) holds for $t\ge2$. The normalized solution count of $f_0$ is unchanged on lifting since the equation is primitive.

The density of $f_0$ is the old density minus $S_h$, since each term has its prescribed mean regardless of its residue. Its representation has smaller least common multiple. This rules out $S_h\lt0$. It actually also rules out equality, though nonnegativity suffices.

If a gap exceeds $G$, shrink it to $G$. For a prime greater than $P_0$, shrink any gap exceeding one to one. A shrinkage by $u$ changes density by $`(p^u-1)S_h\ge0`$ and decreases $m$. This contradicts minimality, so the small prime exponents are at most $LG$ and the large prime exponents at most $L$.

For a prime greater than $P_0$ all the tails are nonnegative. Multiplying each signed density term by $w(k_j)$ for any nondecreasing function with $w(0)=1$ cannot decrease total density. Indeed the change is the sum over consecutive heights of the increment in $w$ times the corresponding tail. In particular this applies to replacing $p$ by a smaller unused prime $p'\gt P_0$, with $`w(k)=(p/p')^k`$, and to deleting the prime altogether, with $w(k)=p^k$. Replacement preserves the lists by the lemma. For deletion we need the next argument.

## 3. How many large primes are essential?

If deleting one large prime preserved Booleanity and freeness, the preceding density calculation would contradict minimality. A failure after deletion gives a new bad global array for one slot or for a solving tuple. Let its **positive requirements** be the entries where it has a one. Those requirements alone must be impossible at the deleted prime. Otherwise any local array meeting them could be combined with the other arrays giving the failure, and the coordinatewise minimum would still be the bad array. All the positive requirements are possible together at every other prime.

At the deleted prime, a failure within any single slot is witnessed by two incompatible labeled congruences, since prime powers are nested. Otherwise the positive requirements within each slot amount to the deepest one there, or no condition if the slot is unrestricted. Failure for a solving tuple is then witnessed by one choice of a label or the unrestricted symbol in each of the $t$ slots. These witnesses use only positive requirements and so remain possible at every other prime. A pair of incompatible labels needs no slot index, as it concerns one variable.

There are at most $`L^2+(L+1)^t=J`$ possible witnesses of these two kinds. No witness can serve for two deleted primes. Hence at most $J$ primes greater than $P_0$ occur. They must form an initial segment of those primes by the smaller-prime replacement in Section 2. This proves divisibility by (6). One may enumerate all signed representations using its divisors and check Booleanity and the equation directly, which proves Theorem B.

## 4. Link to the Fourier criterion

The Fourier norm of a single class in a compatible period is one. Conversely [Sanders's quantitative idempotent theorem, Theorem 1.1](https://arxiv.org/pdf/1610.07092#page=2), gives an integer linear combination of coset indicators with total absolute coefficient bounded in terms of the Fourier norm alone, at most $`\exp(C^{4+o(1)})`$ for norm at most $C$ as $C\to\infty$. Cosets in a cyclic group are precisely residue classes. Repeating terms gives (5).

Thus if the limit in [Theorem A](criterion.md) is at most $C$, an optimizer has length bounded in terms of $C$ by that theorem of Sanders. Taking any valid integer length bound $L$ gives an attaining period dividing (6). The replacement need not preserve the Fourier norm. Formula (6) is explicit in $L$ and uses no unspecified constant from the idempotent theorem. It does not supply an a priori length bound for arbitrary input equations.
