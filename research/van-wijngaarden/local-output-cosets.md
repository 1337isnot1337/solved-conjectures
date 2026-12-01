# Missing output cosets rule out two independent quadratic coordinates

**Partial theorem.** In any finite monoid separator for the divisor-sum graph, the minimal group must have at least **three** independent quadratic characters. There is no restriction here on its odd part or the sizes of its cyclic 2-power factors. The proof varies a local valuation while holding a prescribed subgroup of first-output labels fixed.

Use the data $A,r,\alpha,\delta,L,g,\gamma$ of the [periodic-correction reduction](local-corrections.md). For an essential odd local prime $q$, write $U=U_q$ for the proper subgroup constructed in the [local character theorem](local-prime-characters.md). We use three consequences proved there.

- The subgroup contains $2A$, and each $u\in U$ has a representative $t$ coprime to any prescribed finite set with $q\nmid\sigma(t)$.
- Every quadratic character killing $U$ kills every correction $\delta(n)$. Thus $\delta(n)\in U$ by finite abelian duality.
- Those same characters kill $r(q)$ and $r(p)$ at every prime $p\equiv1\pmod q$. Thus these labels belong to $U$ as well.

Consider the subset of the finite quotient $A/\alpha U$ given by
```math
\mathcal C_q=\{r(\sigma(n))+\alpha U:\ q\nmid\sigma(n),\ n\ge1\}.
```
**Claim.** If $q$ is essential then $\mathcal C_q$ is a proper subset.

To prove it, start with any $n$ in this definition. For each desired truncated $q$-valuation choose $j\ge1$ with that valuation and with the other prime-power factors of $L$ dividing $j$. Take a fresh prime $p\equiv1\pmod L$, and put $s=p^{j-1}$. Then $r(s)\in U$, $\sigma(s)\equiv j\pmod L$, and $s$ is coprime to $nL$. For any $u\in U$ choose a further multiplier $t$ coprime to $nsL$ with $q\nmid\sigma(t)$ and $r(t)=u-r(s)$. The input $nst$ has first-output label
```math
r(\sigma(nst))=r(\sigma(n))+\alpha u,
```
using the coprime product and the vanishing corrections on $s,t$. Its first output realizes the prescribed truncated $q$-valuation, and every other local valuation is saturated. Thus **on the whole coset** $r(\sigma(n))+\alpha U$ the invariant test satisfies
```math
g(w)=g(\alpha w+d_j),
```
where $d_j$ is the correction for that specific local pattern. If $\mathcal C_q$ covered the quotient, this identity would hold for all $w\in A$. Comparing with $g(w)=g(\alpha w+\gamma)$ and using the trivial translation stabilizer would force $d_j=\gamma$ independently of the valuation at $q$, contradicting essentiality. This proves the claim.

## When the quotient has two elements

If $[A:U]=2$ then $\mathcal C_q$ contains zero by $n=1$ and must consist of zero alone. In particular for all $e\ge1$, using $n=q^e$ gives
```math
r(\sigma(q^e))\in\alpha U,\qquad
\delta(q^e)=r(\sigma(q^e))-\alpha(e r(q))\in U\cap\alpha U .
```
More generally the unique nonprincipal character $\chi$ killing $U$ satisfies $\chi(\alpha^{-1}r(\sigma(n)))=1$ for every $n$ with $q\nmid\sigma(n)$.

Let $V=A/2A$. Some odd prime $q$ has a correction that is nonzero in $V$. Otherwise the relations at the odd inputs $5^2$ and 31 would force $r(31)=r(2)=0$ in $V$, and then all labels would vanish by induction on the primes, as in the local character proof. Suppose $\dim V=2$. For this $q$, the proper space $U/2A$ contains the nonzero projected correction, hence is a line. Its character $\chi$ cannot be fixed by $\alpha$ by the same proof. Thus $U/2A$ and $\alpha U/2A$ are distinct lines, with zero intersection. The displayed inclusion would make **every** correction at $q$ vanish in $V$, a contradiction. Dimension one was already excluded, and $A$ is a quotient of the original minimal group. This proves the theorem.

This argument gives a necessary missing-coset condition for every essential odd prime in all higher dimensions. Whether such a group action exists, and whether the actual integer orbits meet, remain [open](README.md).
