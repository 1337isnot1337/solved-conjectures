# A forced recurrence on ternary shells

Fix an integer $`b\ge 2`$ and let $`C`$ consist of the nonnegative integers whose ternary digits belong to $`\{0,1\}`$. Write $`C_k=C\cap[0,3^k)`$ and $`L_k=(3^k-1)/2`$. Suppose a normalized finite-seed Stanley sequence $`S`$ has the following property for every sufficiently large $`k`$. Its occupied rows of width $`b`$ with high index in $`[3^k,3^{k+1})`$ are exactly $`3^k+C_k`$, and every such row has the same nonempty low digit set $`D_k\subseteq[0,b)`$. Allow all earlier rows to be arbitrary. No periodicity or equal cardinality of the $`D_k`$ is assumed.

**The shell rule.** Let $`Z=S\cap[0,b)`$. To compute $`D_{k+1}`$ from $`D_k`$, mark the forbidden digits

```math
F_k=\{2u-z-b:u\in D_k,\ z\in Z\}\cap[0,b).
```

Scan the digits from zero upwards, taking a digit if it is outside $`F_k`$ and is not the strict reflection of two previously taken digits. For all sufficiently large $`k`$ this gives exactly $`D_{k+1}`$. In particular the masks are eventually periodic. Only the elements of $`D_k`$ at least $`\lceil b/2\rceil`$ influence the next mask, so the eventual period is at most $`2^{\lfloor b/2\rfloor}`$.

Indeed, put $`h=3^{k+1}`$. The largest occupied high row below $`h`$ is $`L_{k+1}=(h-1)/2`$, with mask $`D_k`$. Two witnesses from below row $`h`$ can reach row $`h`$ only if their high reflection is $`h-1`$. This is the maximum possible value, forcing the first high index to be zero and the middle one to be $`L_{k+1}`$. The possible low targets are exactly $`F_k`$. A pair with one witness in row $`h`$ and one below has reflection above the row for all sufficiently large $`h`$. The only other covers are ordinary ordered pairs inside row $`h`$. Every unselected target here must be covered since the seed has only finitely many omissions. This proves the rule.

**Each recurrent mask is modular up to translation.** Take a transition $`D\to E`$ occurring infinitely often. For each fixed $`R\ge0`$, the part of $`S`$ from $`bh`$ through $`bh+R`$ agrees, after translation by $`-bh`$, with $`(E+bC)\cap[0,R]`$ along all sufficiently large occurrences. A pair from below $`bh`$ cannot reach beyond $`bh+b-2`$, and a pair straddling $`bh`$ has reflection greater than $`bh+R`$ eventually. Thus $`E+bC`$ is three-free and every missing integer at least $`b`$ has an ordered cover within $`E+bC`$. Translating by $`-\min E`$ gives a finite-seed Stanley sequence. The [exact block-product criterion](all-blocks.md), with high set $`C`$ having infinitely many consecutive pairs, implies that $`E-\min E`$ is a modular set modulo $`b`$ in the sense of [Moy and Rolnick, Definition 2.2](https://arxiv.org/abs/1502.06013). In particular each missing residue has an ordered modular cover. A bounded translation of the low digits also preserves these modular cover and three-freeness conditions.

**The precise growth test.** Let $`p_k=|D_k|`$ and $`d=\log_2 3`$. If the cardinalities on the eventual period are all $`p`$, the normalized term liminf and limsup are exactly $`b/(2p^d)`$ and $`b/p^d`$. To see this, pair the ordered terms in every sufficiently large row with those of a fixed list of $`p`$ digits in the same rows of $`bC`$. Paired values differ by at most $`b-1`$, and their enumeration indices differ by a constant from the finite initial segment. The stated extrema follow from those of $`C`$.

If the cardinalities vary on the eventual period, then $`S`$ violates both alternatives of the full finite-seed dichotomy. In fact the number $`N_k`$ of terms before row $`3^k`$ obeys $`N_{k+1}=N_k+2^k p_k`$. The normalized counts $`N_k/2^k`$ converge along the phases to positive periodic values $`v_k`$ satisfying $`2v_{k+1}=v_k+p_k`$. These values are nonconstant whenever the $`p_k`$ are nonconstant. The first term at row $`3^k`$ is $`b3^k+O(b)`$ and its predecessor is $`b(3^k-1)/2+O(b)`$. Their ranks differ by one. Hence

```math
\frac{\limsup_n a_n/n^d}{\liminf_n a_n/n^d}
\ge 2\left(\frac{\max_k v_k}{\min_k v_k}\right)^d>2 .
```

All enumeration indices in shell $`k`$ are comparable to $`2^k`$, and all term values there are comparable to $`3^k`$. This rules out Type 2. A periodic orbit of the finite shell rule alone does not suffice to construct a Stanley sequence: three-freeness and coverage between the shell starts still impose conditions.

**An interface obstruction.** For any transition $`A=D_{k-1}`$ to $`B=D_k`$ with $`k\ge2`$, three-freeness requires

```math
A\cap(b+2\mathbin{\cdot}B-B)=\varnothing,
\qquad
B\cap(2\mathbin{\cdot}A-Z-b)=\varnothing ,
```

where $`2\mathbin{\cdot}B=\{2u:u\in B\}`$. For the first condition the three distinct high indices $`L_k,3^k,L_{k+1}`$ have reflection discrepancy $`2\cdot3^k-L_k-L_{k+1}=1`$. A low discrepancy of $`-b`$ would give a progression in $`S`$. The second condition is the forbidden set at the shell start. These restrictions apply whatever the initial finite irregularity. The existence of an actual unequal-cardinality orbit remains open.
