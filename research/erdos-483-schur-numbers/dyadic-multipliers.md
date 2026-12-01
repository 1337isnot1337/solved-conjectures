# Multiplication by five and the number of dyadic colours

Let $G=C_{2^m}$. Suppose a sum-free colouring of its nonzero elements uses $k$ colours and multiplication by five permutes the colour classes. Then

```math
 m\le k.
```

The colouring by the exact exponent of two attains equality. The result allows nonsymmetric colours and any permutation of them. It also holds in the form $m-e\le k$ if a single permutation describes multiplication by five on all but $e$ of the valuation levels. The [tower criterion](finite-abelian-transfer.md#the-same-limiting-constant-on-every-fixed-prime-power-tower) makes the unrestricted asymptotic lower bound on these groups equivalent to Erdős #483.

## Counting levels by colour orbits

Call the valuation-$`j`$ set a level, for $0\le j<m$. Divide each level into two branches according as the odd part is $1$ or $3$ modulo four. At the last level count the sole point in both branches. Multiplication by five is transitive on each branch. Indeed $v_2(5^{2^a}-1)=a+2$ for $a\ge0$, by successive factorization into a difference and a sum of odd powers with $v_2(5^{2^a}+1)=1$. Thus five generates all units congruent to one modulo four, including their images at smaller moduli.

Call a level good if the stated permutation rule holds throughout it. On every good branch the colours occurring form one complete orbit $O$ of the permutation. Its length $t$ is a power of two because it divides the branch length. In that branch each colour of $O$ occupies an entire residue class modulo $2^{j+2+\log_2 t}$, interpreted as a singleton if that modulus exceeds the group order. This follows by running through the powers of $5^t$. If $O$ first occurs on a good level $j$, every colour in it therefore contains such a coset. The differences in each coset fill the subgroup of multiples of $2^{j+2+\log_2 t}$. A sum-free set misses its own differences. No colour of $O$ can occur at any level at or above $j+2+\log_2 t$.

For $t\ge4$ the orbit thus accounts for at most $2(2+\log_2 t)\le2t$ good branches. For $t=1$ the first coset is $2^j u$ modulo $2^{j+2}$ for odd $u$. Its double sumset contains the whole next level, if present. Its differences exclude all subsequent levels. The orbit accounts for at most two good branches.

For $t=2$ the good appearances of $O$ are within three consecutive levels. If at most two of these levels contain the orbit, its branch count is at most four. If it occurs at all three, consider any good branch with odd part $u$ modulo four occupied by $O$. Each of its two colours contains a coset with odd part fixed modulo eight and congruent to $u$ modulo four. The sum of this coset with itself fills the entire branch with odd part $u$ modulo four at the next level. Hence the sets of branches occupied by $O$ at consecutive good levels are disjoint as subsets of the two branch names. When all three consecutive levels contain $O$, each contributes only one branch. This again gives at most $2t$ good branches.

Summing over the disjoint permutation orbits that occur at good levels gives $2(m-e)\le2k$. In particular, if a colouring saves $r=m-k>0$ colours compared with valuation colouring, **every** global relabelling must fail on at least $r$ different levels.

As one consequence, if the class indicators, including the singleton identity class, span a space closed under additive convolution over the rationals, then $m\le k$. For any colour class $A$ take the fivefold convolution of its indicator. The coefficients are integers constant on each class. In the group algebra modulo five its reduction is the indicator of $5A$, by the Frobenius identity and invertibility of five on $G$. Thus $5A$ is a union of classes. Their images partition the group into the original number of nonempty parts, so each image is one class. This is a special case of the Schur ring multiplier theorem. [Muzychuk and Ponomarenko, multiplier theorems](https://www.sciencedirect.com/science/article/pii/S019566980800245X)

## A bound with separate rules on each branch

Even if multiplication by five follows a different colour permutation on **every branch of every level**, one still has $m\le3k$. To see this, for each nonempty colour $A$ put $L=\max_{x\in A}v_2(x)$. On any branch at level $j$ the portion of $A$ is either empty or one dyadic coset, by transitivity and the local permutation rule. A coset in $A$ can have size at most $2^{m-L-1}$: otherwise its differences would contain every element of valuation $L$, including one in $A$. Thus the fraction of level $j$ occupied by $A$ is at most $\min(1,2^{1+j-L})$ for $j\le L$ and zero above $L$. Summing this fraction over $j$ gives at most three. Summing next over the colours counts each of the $m$ levels once. More generally, if only $m-e$ levels have these branchwise rules, the same argument counting just those levels gives $m-e\le3k$.

The unrestricted colouring in #483 can violate the permutation rule on many levels. Neither bound controls those violations.
