# Binary recursions from partial additive maps

The [finite abelian transfer](finite-abelian-transfer.md) makes any binary construction with unbounded dimension gain per colour a sufficient disproof of Erdős problem 483. Write $s_2(d)$ for the least number of sum-free colours on $`\mathbb F_2^d\setminus\{0\}`$. The following rule includes the one-reserved-colour recursion of Bishnoi, Cames van Batenburg and Ravi. [Projective colouring paper, Lemma 2](https://arxiv.org/abs/2512.01760)

In $V=\mathbb F_2^d$ let $0\in U$ and partition $C=V\setminus U$ into $h$ sum-free classes. Suppose $f:U\to\mathbb F_2^s$ has $`f^{-1}(0)=\{0\}`$ and satisfies $f(u)+f(v)=f(u+v)$ whenever $u,v,u+v\in U$. Call $d-s$ the gain. For $n\ge s$,

```math
 s_2(n+d-s)\le s_2(n)+h.
```

Indeed write the larger space as $W\oplus V$ with $\dim W=n-s$. Give $(w,v)$ its $C$-colour if $v\in C$. Otherwise use the colour of $(w,f(v))$ in an $s_2(n)$-colouring of $W\oplus\mathbb F_2^s$, with disjoint palettes. Only the origin maps to zero under the second rule. Monochromatic triples would project to triples in the corresponding input colouring. Iteration and the transfer give Schur growth rate at least $2^{(d-s)/h}$ whenever $d>s$ and $h\ge1$.

## Sparse complements force linearity

**Proposition.** If $|U|>2|V|/3$, then $f$ extends to a linear map $V\to\mathbb F_2^s$. Consequently $C$ already contains the nonzero points of an $h$-coloured subspace of dimension at least $d-s$.

Set $N=|V|$, $c=|C|$ and, for $x\in V$, $D_x=U\cap(U+x)$, $I_x=|C\cap(C+x)|$. We have $|D_x|=N-2c+I_x>0$. For $w\in D_x$ consider the derivative $f(w)+f(w+x)$. If its values at $w,w'$ differ, both $w+w'$ and $w+w'+x$ must lie in $C$. Indeed membership of the former in $U$ permits addition of the pairs $(w,w')$ and $(w+x,w'+x)$, giving the same sum. Membership of the latter in $U$ permits the same argument with the crossed pairs. For each $w$ there are at most $I_x$ choices of $w'$ with a different derivative. Two distinct derivative values would give $|D_x|\le2I_x$, since every point differs from at least one of two witnesses. But $N-2c>I_x$ when $c<N/3$.

Write $L(x)$ for the common derivative. For any $x,y$, the three conditions $w,w+x,w+x+y\in U$ exclude at most $3c<N$ choices of $w$. The derivatives along the resulting triangle give $L(x)+L(y)=L(x+y)$. Taking $w=0$ for $x\in U$ shows that $L$ extends $f$. Its kernel has the asserted dimension and intersects $U$ only at zero.

Thus, for example, starting with the sparse edge differences of an embedded Ramsey colouring and retaining their entire complement as $U$ gives a linear map whenever those differences occupy less than one third of $V$.

## Sharp gains for one or two new colours

**Theorem.** The largest gain using one new colour is one dimension. The largest gain using two new colours is three dimensions. The upper bounds even hold under the weaker requirement that distinct members of the same fibre have their sum in $C$ and that $`f^{-1}(0)=\{0\}`$. Partial additivity and the condition at zero imply this requirement.

A fibre induces a triangle-free $h$-edge-colouring on its elements by the colours of their pairwise sums. Hence its size is less than the diagonal triangle Ramsey number $R_h(3)$. For $h=1$ every fibre has at most two points, and the zero fibre has only one. Also $|U|\ge N/2$ because a sum-free class $A$ is disjoint from $a+A$ for $a\in A$. Thus $2^{d-1}\le |U|\le2^{s+1}-1$, forcing $d-s\le1$. Removing the nonzero point of $\mathbb F_2$ attains equality.

For $h=2$, call the classes red and blue. First, $|U|\ge N/4$. Otherwise, starting with the zero subspace $P$, repeatedly choose $x$ outside $P+U$. The extended subspace $P\cup(x+P)$ still has all its nonzero elements outside $U$. Such a choice is possible while $|P|\le4$, giving a three-dimensional space covered away from zero by two sum-free classes. This is impossible. Each class in an eight-point space has size at most four. If $A$ has four points, $a+A$ equals its complement for every $a\in A$. Fixing $a_0\in A$, the complement $a_0+A$ is a subgroup, since for each of its elements $a_0+a$, translation by that element preserves $A$ and its complement. Its three nonzero points form a triple in the other colour.

Every fibre has at most five points. Indeed, among the five edges from a vertex of a two-coloured $K_6$, three have the same colour and the three corresponding neighbours cannot avoid a monochromatic triangle. If every fibre has size at most four, then $|U|\le4\cdot2^s-3$, and the lower bound $N/4$ excludes $d-s\ge4$.

It remains to treat a five-point fibre $T$. Each vertex of its induced $K_5$ has red and blue degree two by the same neighbourhood argument. Both colours form five-cycles. No four points of $T$ can sum to zero. In such a parallelogram the six edges come in three pairs of equal differences, so the red edge count would be even. Deleting any vertex of the red five-cycle leaves precisely three red edges. Accordingly the affine span of $T$ has dimension four.

Let $H$ be the four-dimensional direction space of this affine span. The five red edge differences around the cycle sum to zero, and any four are independent. For a proper nonempty subset of the cycle edges the odd-degree endpoints are a nonempty even subset of the five vertices. Its sum cannot vanish, by affine independence. The same holds for the five blue differences.

In any coset of $H$, the red points form an independent set in the Cayley graph generated by the five red differences. This graph has independence number five. To see this, identify $H$ with the even subsets of a five-element set, with symmetric difference as addition. The five generators correspond to the five four-element subsets, since these too have only the full five-term relation. Translate an independent set to contain the empty set. Its other elements are pairwise intersecting two-element subsets. At most four exist in such a family, since it is a star or is contained in a triangle. The same bound applies to the blue points of every coset. Thus $|U|\ge6N/16$. The five-point bound on all fibres gives $|U|\le5\cdot2^s-4$. These inequalities again exclude $d-s\ge4$. The sixteen-vertex Cayley graph here is the degree-five Clebsch graph. [Cameron, *Three Clebsch graphs?*, §9.2](https://cameroncounts.wordpress.com/wp-content/uploads/2018/10/acnotes3.pdf#page=84)

For attainment, partition the nonzero elements of the additive group of $\mathbb F_{16}$ into its three multiplicative cosets of the order-five subgroup. Each coset is sum-free. In the subgroup two distinct elements cannot sum to a third, since the five fifth roots have just the full five-term binary relation: the order of 2 modulo 5 is four, so the minimal polynomial of a primitive fifth root over $\mathbb F_2$ is $1+X+X^2+X^3+X^4$. Repeated additions give zero. Reserve one coset together with zero as $U$ and send each nonzero member of $U$ to $1\in\mathbb F_2$. This is an admissible partial additive map. It has $h=2$, $d=4$, $s=1$, as in the known recursion. [Bishnoi, Cames van Batenburg and Ravi](https://arxiv.org/abs/2512.01760)

The bounds apply to arbitrary dimension and arbitrary choices of the partial map within this recursion. The question for #483 is whether the gain divided by $h$ can grow without bound as $h$ increases, or whether an entirely different colouring yields unbounded group order per exponential colour budget.
