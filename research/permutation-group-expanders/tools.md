# Three operations on generating lists

A list $S$ in a finite group $G$ has **bias** at most $b$ if
```math
 \left\|\mathbb E_{s\in S}\pi(s)\right\|_{\rm op}\le b
```
for each nontrivial irreducible unitary representation $\pi$ of $G$. The average is over positions. Equivalently this is the norm on the complement of the constants in the regular representation, by complete reducibility and the decomposition of that representation. Thus bias below one implies generation. A proper generated subgroup would fix a nonconstant function on the cosets. For an inverse-closed list the bias is the maximum absolute nonconstant eigenvalue of normalized Cayley adjacency.

Call a nonempty list **good** if its bias is at most $1/2$. For the trivial group use the list consisting of the identity. In size estimates logarithms have base two.

## Amplify a gap

Suppose the initial bias bound is $1-\delta$ with $0<\delta\le1$. In time polynomial in the list length $m$ and $1/\delta$, using only group operations, we can make a good list of length
```math
 O\big(m(1/\delta)^{O(1)}\big).
```

Here are details of the derandomized squaring step used in this problem by [Arvind, Mukhopadhyay, Nimbhorkar and Vasudev, Appendix C](https://arxiv.org/pdf/1201.3181#page=14). Repeat entries as evenly as possible up to the next square size $a^2\ge m$ with $a=\lceil\sqrt m\rceil$. The original copy has weight at least $1/4$, so the gap remains at least $\delta/4$.

On the square of indices modulo $a$, use the eight permutations
```math
 (x,y)\mapsto(x+2y+c,y),\quad (x,y)\mapsto(x,y+2x+c)
 \quad(c=0,1)
```
and their inverses. Make this walk lazy by adding eight identity choices, and take the $`128`$th power. By the [Gabber–Galil estimate, Hoory–Linial–Wigderson, Construction 8.1 and Theorem 8.2](https://www.cs.huji.ac.il/~nati/PAPERS/expander_survey.pdf), the lazy walk has nonconstant norm at most $(1+5\sqrt2/8)/2<31/32$. Thus the powered walk $P$ has nonconstant norm at most $\tau=1/10$. Its degree $16^{128}$ is an absolute constant and a square. A one-point space needs no estimate.

Suppose the current entries are $s_i$ with bias at most $b$. Replace them by the ordered products $s_j s_i$ along all labeled directed edges $i\to j$ of $P$. For unit vectors $v,w$ put $f(i)=\pi(s_i)v$ and $`g(j)=\pi(s_j)^*w`$. The matrix coefficient of the resulting average is the inner product of $Pf$ and $g$ with normalized counting measure. If the two mean vectors have norms $x,y\le b$, splitting off constants gives the bound
```math
 xy+\tau\sqrt{1-x^2}\sqrt{1-y^2}
 \le \tau+(1-\tau)(x^2+y^2)/2
 \le \tau+(1-\tau)b^2.
```
This bound uses $P$ tensored with the identity on the representation space. For $b>1/2$ the guaranteed gap grows by a factor $(1-\tau)(1+b)\ge27/20$. The number of rounds needed is $O(1+\log(1/\delta))$. Lengths remain squares, proving the claim. Appending inverses preserves any bias bound.

## Combine a normal subgroup and a quotient

There is an absolute integer $C\ge2$ such that good lists for $N\triangleleft G$ and $G/N$, of lengths $m_1,m_2$, give a good list for $G$ of length at most $C(m_1+m_2)$. Lift the quotient list arbitrarily. Repeat each list up to a common length $\max(m_1,m_2)$ as evenly as possible. Complete copies have weight at least $1/2$ in each, so each bias bound rises at most to $3/4$ in its own group.

In an irreducible representation of $G$, the $N$-fixed space is $G$-invariant. If it is zero, restriction to $N$ has no trivial constituent and its half of the concatenation has norm at most $3/4$. If it is the whole space, a nontrivial representation factors through a nontrivial irreducible of the quotient and the other half gives that bound. The union has bias at most $7/8$. Amplify as above. This is the normal extension principle of [Arvind and coauthors, §2](https://arxiv.org/pdf/1201.3181#page=3) and [Chen–Moore–Russell, §5](https://arxiv.org/pdf/1304.5010).

Consequently, given good lists of lengths $m_i$ for the $l$ successive factors of a series in which **every term is normal in the top group**, we can build a good list of length at most
```math
 C^{\lceil\log l\rceil}\sum_{i=1}^l m_i
```
Split each interval into two lengths differing by at most one, combine, and count the ancestors of each leaf. Normality ensures every quotient used by this tree exists. In particular, a composition series alone would not justify the argument. The [product construction](synchronization.md) uses chief series for this reason.

## Compress an entire permutation group into short words

For every permutation group $U$ given by generators, we can deterministically find $O(1+\log |U|)$ generators of word diameter $O(1+\log |U|)$ in polynomial time in the permutation input. This statement also passes to any quotient by projecting the generators.

Take a pointwise stabilizer chain down to the identity and discard steps of index one. At a step let $V$ act on the orbit of a chosen point $\alpha$, of size $a\ge2$, with point stabilizer $W$. Start with $`B=\{\alpha\}`$. The mean of $|B\cap gB|$ over uniform $g\in V$ is $|B|^2/a$ by transitivity. Find a $g$ doing at least as well for growth and replace $B$ by $B\cup gB$. While $|B|\le a/2$, its size grows by a factor at least $3/2$. Thereafter the missing size at least halves until it is zero.

For the deterministic choice, condition $g$ successively to cosets $xU'$ of a pointwise stabilizer in a chain for $V$. Its conditional mean intersection is
```math
 \sum_{\beta\in B}\frac{|x(U'\beta)\cap B|}{|U'\beta|}.
```
The next cosets are found using orbit representatives of one point. Pick a coset of no greater conditional mean and continue to the identity stabilizer. All orbit sizes are bounded by the permutation degree and the rational sums have polynomial bit length. At termination we have the desired element.

The chosen $O(\log a)$ elements move $\alpha$ to any point of the orbit by a subword in the order of construction, since each update takes the union with a left translate. Thus every element of $V$ is such a word times an element of $W$. Both the lengths and numbers of generators add along the chain, and $\sum\log a=\log |U|$. For the trivial group include only the identity.

If a list of $d$ generators has diameter at most $D$ in generators and inverses, the lazy symmetric list (half identities, half uniform generators and inverses) has gap at least $1/(2dD^2)$ for a nontrivial group. Indeed for any unit $v$ in a nontrivial irreducible, the average of $`\|\pi(g)v-v\|^2`$ over $G$ is two. Some generator moves $v$ by at least $\sqrt2/D$ by telescoping a word. The lazy average is positive semidefinite and its energy at $v$ is the mean squared generator displacement divided by four. Amplification now gives a good list of length polynomial in $1+\log |U|$ even for the projected group.

All these costs are for explicit generators. They do not require enumerating the group or computing an irreducible representation.
