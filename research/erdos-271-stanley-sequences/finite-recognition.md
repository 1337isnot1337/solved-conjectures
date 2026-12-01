# A finite test for the ternary high part

Write $`C=S(0)`$. Let $`S`$ be a finite-seed Stanley sequence starting at zero and let $`h`$ be the greatest omitted integer, using $`-1`$ if there are none. Definitions are in [the block theorem](blocks.md).

**Proposition.** For any $`b\ge2`$ with $`3b>h`$, put $`D=S\cap[0,b)`$. If

```math
S\cap[0,4b)=D\ \cup\ (b+D)\ \cup\ (3b+D),
```

then $`S=D+bC`$. The converse follows directly from the first four digits of the indicator of $`C`$. There is no hypothesis on the number of points in $`D`$ or the gap between the first two blocks.

**Proof.** First, if $`u,v,r\in D`$ and $`2u-v-r`$ is a multiple of $`b`$, it must be $`0`$, $`b`$ or $`-b`$. In the zero case three-freeness gives $`u=v=r`$. In the positive case $`2u=v+(b+r)`$ is a forbidden progression in the first two blocks. In the negative case $`2(b+u)=(b+v)+r`$ is one. The endpoints in each wrapped case are distinct. Thus $`D`$ is three-free modulo $`b`$, including possible repeated endpoints in the residue group.

Next fix a missing digit $`0\le r<b`$. The integer $`3b+r`$ is outside $`S`$ and exceeds $`h`$, so it has an ordered cover $`x<y`$ in the prefix. Write $`x=bi+v`$, $`y=bj+u`$, where $`i,j\in\{0,1,3\}`$ and $`u,v\in D`$. The integer $`2j-i`$ is one of $`2,3,4`$. If it equals $`2`$, the low digits satisfy $`2u-v=b+r`$ and hence $`u>v`$. If it equals $`3`$, the only choice is $`i=j=3`$, forcing $`u>v`$ and $`2u-v=r`$. The value $`4`$ is impossible with these high indices. Every missing digit therefore has an ordered cover modulo $`b`$, represented by $`r`$ or $`r+b`$ as an integer.

These two properties are precisely the hypotheses on a modular set in [Moy and Rolnick, Theorem 2.4(i)](https://arxiv.org/abs/1502.06013). For completeness, put $`U=D+bC`$. A progression in $`U`$ has identical low digits by modular three-freeness, and its high digits then form a progression in $`C`$. Thus $`U`$ is three-free. To cover $`bt+r\notin U`$ for $`t\ge4`$, distinguish two cases. If $`r\in D`$, then $`t\notin C`$, and any ordered cover of $`t`$ in $`C`$ lifts using the common digit $`r`$. Otherwise choose $`v<u`$ in $`D`$ with $`2u-v=r+eb`$ for $`e\in\{0,1\}`$. The integer $`t-e`$ is either in $`C`$ or covered by $`C`$. Use its diagonal representation in the first instance and an ordered one in the second; appending the digits $`v,u`$ gives an ordered cover in both instances. So $`S`$ and $`U`$ agree below $`4b`$, are three-free, and cover every missing integer thereafter. Greedy induction proves equality. ∎

Rolnick's [Proposition 2.3](https://arxiv.org/abs/1408.1940) certifies independence from a repeated block of dyadic cardinality and a gap condition. Here the fourth block supplies an ordered modular cover even for early omitted residues. Once this cover is obtained, the classical modular structure theorem applies. The proof gives no bound on where such a block must appear, and does not require every Type 1 sequence to have one.
