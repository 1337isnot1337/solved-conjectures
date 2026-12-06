# The exact density of dissociated powers from a finite carry graph

Let $`b_n(\alpha)`$ be the largest number of positions one can retain in $`1,\alpha,\ldots,\alpha^{n-1}`$ so that their binary subset sums are all distinct. Equivalently the retained sites support no nonzero signed word with digits $`-1,0,1`$ that evaluates to zero. For every algebraic unit $`\alpha`$ with no conjugate on the unit circle, the limiting density is rational and is attained by a single periodic set of positions. The entire sequence $`b_n`$ is eventually periodic after subtraction of its linear growth term. For the plastic number $`\rho`$, the positive root of $`T^3-T-1`$, it is exactly
```math
 b_0=0,\qquad b_1=1,\qquad b_2=2,\qquad b_3=3,\qquad
 b_n=1+\lceil n/3\rceil\quad(n\ge4).
```
The periodic mask keeping every third site therefore attains the maximum possible density $`1/3`$. The general period approximation for arbitrary nontorsion units allows conjugates on the unit circle. [Periodic dissociated sets](periodic-dissociated-powers-and-the-mahler-gap.md#repeating-finite-certificates).

## From zero words to admissible masks

Read a signed word from highest to lowest exponent starting at $`c=0`$, with update $`c\mapsto\alpha c+u`$ for $`u\in\{-1,0,1\}`$. On a run that ends at zero, the value of every intermediate carry under an embedding $`\sigma`$ satisfies
```math
 |\sigma c|<
 \begin{cases}
      1/(1-|\sigma\alpha|), &|\sigma\alpha|<1,
      \\ 1/(|\sigma\alpha|-1), &|\sigma\alpha|>1 .
 \end{cases}
```
The first inequality sums the previous digits, and the second expresses the carry in terms of the remaining digits divided by successive powers. Carries belong to $`\mathbb Z[\alpha]`$, a lattice in its real and complex embeddings. The displayed bounds therefore leave finitely many possibilities. An explicit finite superset can be obtained by solving the Vandermonde system for the power-basis coordinates with rational outward bounds. Within any such superset keep exactly those states reachable from zero and from which zero is reachable. Every zero word stays in this finite graph. Conversely any path from zero back to zero evaluates to zero by its updates. Finite automata for zero words are classical in Pisot numeration. [Frougny and Sakarovitch, *Number representation and finite automata*, §2.3](https://perso.telecom-paristech.fr/jsaka/PUB/Files/CANT-NRFA.pdf).

To test a mask, start with an empty set of possible **nontrivial** carries. At an unselected site apply the zero-digit transition to each carry. At a selected site apply all three transitions and also start a signed word with $`+1`$ or $`-1`$. Discard carries outside the finite graph. If a nontrivial path reaches zero, reject the mask. Any accepted update produces a new set of nonzero carries. A mask is rejected exactly when some nonempty signed support among its selected sites vanishes. The set of carries is symmetric, so one may keep a single representative of each sign pair.

The reachable, nonrejecting sets form a finite directed graph. Give each transition weight one for selecting its site and zero for omitting it. Then $`b_n`$ is the maximum weight of a length-$`n`$ walk from the empty set. Any state can return to the empty set by omitting sufficiently many sites. Each nonzero carry then follows $`c,\alpha c,\alpha^2c,\ldots`$ until it leaves the finite graph, because $`\alpha`$ is nontorsion. Thus these states communicate.

Let $`\lambda=a/b`$ in lowest terms be the largest mean weight of a directed cycle. Removing cycles from a walk gives an upper bound $`n\lambda+O_\alpha(1)`$. Following a path to a maximizing cycle and then repeating it gives the reverse bound, uniformly over the initial state. The periodic repetition of the cycle's mask is itself dissociated. Every finite piece is a substring of an accepted walk reached from the empty state, so no such piece can contain a signed return.

For every state $`s`$, let $`V_n(s)`$ be the maximum weight for the next $`n`$ sites, with $`V_0=0`$. The vector updates by taking the maximum of the edge weight plus the preceding value at the destination. Consequently the integer vectors $`b V_n(s)-na`$ are bounded and obey a time-independent update. Two coincide, and every later vector repeats with the same period. This gives the claimed eventual periodicity and a finite method to certify an exact formula.

## The plastic number

Write a carry as $`a+b\rho+c\rho^2`$. The signed update and its inverse on integral triples are
```math
 (a,b,c)\longmapsto(c+u,a+c,b),\qquad
 (a,b,c)\longmapsto(b-a+u,c,a-u).
```
The real root satisfies $`1.324<\rho<1.325`$ by substitution. Its two complex conjugates have modulus $`\rho^{-1/2}<0.87`$. The carry's three embedded values thus have absolute values below $`3.1,8,8`$, respectively. The Vandermonde determinant has modulus $`\sqrt{23}>4`$ from the discriminant. Its entries have modulus below two, so its two-by-two minors have modulus below eight. Cramer's rule gives $`\max(|a|,|b|,|c|)<48`$. We use the following looser integer box.
```math
 \max(|a|,|b|,|c|)\le70,\qquad
       |1600a+2120b+2809c|\le6400 .
```
The linear form divided by 1600 evaluates the carry at $`53/40=1.325`$. Its difference from the real embedding is below $`70(0.001)(1+2\cdot1.325)<0.26`$, which proves that this box contains every returning carry.

Breadth-first search in the box gives 231 carries reachable from zero, of which 179 can return. The mask construction above yields 49 reachable nonrejecting states after identifying opposite carries. Nine integer updates give
```math
 \big(V_n(\varnothing)\big)_{0\le n\le9}
   =(0,1,2,3,3,3,3,4,4,4),\qquad
 V_9(s)=1+V_6(s)\quad\text{for every state }s.
```
The update commutes with adding a constant to all entries, proving $`V_{n+3}=1+V_n`$ for $`n\ge6`$ and the formula at the opening. These finite checks use only integral triples, finite sets and maxima. [Exact Python certificate](verify_plastic_dissociated_masks.py).

An explicit optimum at width $`n\ge4`$ retains sites $`0,1,2`$ and the multiples of three from six onward. The first three powers are a rational basis, $`\rho^6=(1+\rho)^2>1+\rho+\rho^2`$, and the later successive powers have ratio $`\rho^3=1+\rho>2`$. Each later term strictly exceeds the sum of all preceding ones.
