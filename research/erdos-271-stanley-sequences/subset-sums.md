# An inverse theorem for subset sums

Let $`S`$ be a normalized finite-seed Stanley sequence, and let $`h`$ be its largest omitted integer, with $`h=-1`$ if there are none. An ordered cover of $`n`$ is an equality $`n=2y-x`$ with $`x<y`$ in the set. For positive weights $`w_1<w_2<\cdots`$, let $`P`$ be the set of all sums over finite subsets of the weights, including zero. Let $`F`$ be any finite nonempty set of nonnegative integer offsets and put $`U=F+P`$.

**Theorem.** If $`S`$ and $`U`$ differ at only finitely many integers, then $`S`$ has Type 1 growth with the precise factor-two oscillation of the classical sequence. If $`S=U`$, then $`S`$ is modular and $`w_{k+2}=3w_{k+1}`$ for every sufficiently large $`k`$. Neither independence of the subset sums nor growth of the weights is assumed.

[Moy and Rolnick, Definition 4.1 and Proposition 4.3](https://arxiv.org/abs/1502.06013) define a basic sequence by a unique subset-sum representation whose weights eventually equal a constant times the powers of three, and deduce its modularity. Here eventual tripling and uniqueness are conclusions under exact equality. The finite-change statement derives the growth without assuming the perturbed set is itself modular.

## Ternary packing and the first uncovered integer

The set $`U`$ is three-free even under finite changes. Any progression in it could be translated by a single unused weight, arbitrarily large, preserving membership in $`U`$ and putting all three terms in $`S`$.

Every element of $`U`$ has a unique representation by an offset and a binary choice of weights. Indeed, cancel common weights from two representations to write $`f+p=g+q`$ with $`p,q`$ supported on disjoint sets. If $`p>0`$, the three numbers $`f,f+p,g+p+q`$ give a progression in $`U`$. If only $`q>0`$, interchange the two representations. If both vanish the offsets agree.

More strongly, the $`3^k`$ sums of the first $`k`$ weights with coefficients $`0,1,2`$ are distinct. A collision would give a nonzero relation with coefficients in $`\{-2,-1,0,1,2\}`$. Each coefficient can be written $`2v-u-z`$ for binary $`u,v,z`$. Combining these coordinates gives three ordinary subset sums in arithmetic progression. Adding a common offset puts them in $`U`$. If the progression were constant, uniqueness of the binary representations would force $`u=v=z`$ in every coordinate, contradicting a nonzero coefficient.

Put $`M_k=\max F+\sum_{i=1}^k w_i`$. Packing those ternary sums into an integer interval gives $`2M_k+1\ge3^k`$. In the other direction,

```math
w_{k+1}\le 2M_k+1
```

for all sufficiently large $`k`$. Otherwise the integer $`2M_k+1`$ is below the next weight and above the maximum possible sum using earlier weights and an offset. Every smaller element of $`S`$ is at most $`M_k`$, since all exceptions are already below $`M_k`$. The integer has neither membership nor an ordered cover and exceeds $`h`$, a contradiction.

Thus $`(M_k+1/2)/3^k`$ is eventually nonincreasing and at least $`1/2`$. Writing its limit as $`L`$, one obtains

```math
M_k\sim L3^k,\qquad w_{k+1}=M_{k+1}-M_k\sim 2L3^k.
```

## Exact growth and rigidity

For all $`k`$ beyond a fixed $`K`$, one has $`w_{k+1}>M_k`$. Hence the higher binary choices order the elements of $`U`$ lexicographically from the most significant differing choice. The low set $`D=F+P_K`$, where $`P_K`$ uses the first $`K`$ weights, has $`m2^K`$ elements for $`m=|F|`$. If $`j`$ has binary digits $`e_i(j)`$ from the least significant upwards, the block of $`m2^K`$ consecutive terms indexed by $`j`$ consists of the increasing elements of $`D`$ translated by

```math
\sum_{i\ge0}e_i(j)w_{K+1+i}
  \sim 2L3^K\sum_{i\ge0}e_i(j)3^i\quad(j\to\infty).
```

For this estimate fix an error tolerance on the tail weight ratios. The finitely many earlier weights contribute a bounded error while the highest selected weight tends to infinity. The ternary sum on the right is the $`j`$th classical term $`c_j`$. Its normalized liminf and limsup are $`1/2`$ and $`1`$ for $`d=\log_2 3`$. Since $`(m2^K)^d=m^d3^K`$, the normalized liminf and limsup for $`U`$ are $`L/m^d`$ and $`2L/m^d`$. Finite changes shift enumeration indices by a fixed integer eventually, preserving both limits. This proves the first assertion.

For the exact assertion we use a two-block criterion. Suppose $`b>h`$, $`D=S\cap[0,b)`$, and the next block is exactly $`b+D`$. Write $`M=\max D`$ and suppose $`b-M>h`$. Then $`S=D+bC`$, where $`C=S(0)`$. To see this, the first two blocks force $`D`$ to be three-free modulo $`b`$ by the wrapped-progression argument in [finite recognition](finite-recognition.md). For a missing digit $`r`$, if it is covered as an integer then its cover is already in $`D`$. Otherwise $`r\le h`$ and $`b+r`$ must be covered. A pair crossing from block zero to block one would require low digits $`u,v\in D`$ with $`2u-v=r-b<-M`$, which is impossible. A pair in the first block reflects to $`r+b`$, and one in the second gives an ordered low cover of $`r`$. Thus all missing digits have ordered modular covers. The modular construction gives $`D+bC`$, with the same first block and ordered coverage of every omitted integer at least $`b`$. Greedy uniqueness proves the criterion.

Now take $`b=w_{k+1}`$ for large $`k`$. The first block has maximum $`M_k`$, the next block repeats it exactly since $`w_{k+2}>2b`$, and $`b-M_k\to\infty`$. The criterion gives $`S=(F+P_k)+bC`$. In this description the first element after $`b+M_k`$ is $`3b`$ since exact normalization gives $`0\in F`$. In the subset-sum description it is $`w_{k+2}`$. This proves eventual exact tripling. ∎

A disproof cannot therefore be obtained by varying the weights of a subset-sum construction, even very sparsely or by unbounded perturbations, while retaining an exact Stanley sequence. No subset-sum representation is known for an arbitrary seed, including the irregular candidate $`\{0,4\}`$.
