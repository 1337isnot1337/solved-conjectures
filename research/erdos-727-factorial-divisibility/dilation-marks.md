# Carry marks change under the dilations used for the joint Dickman law

The [joint Dickman proof, §1.2](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026) uses observables invariant under fixed integer multiplication once the scale is large. It applies this to prime counts in fixed power ranges. The [governor formulation](consecutive-runs.md) needs to detect at least one carry beyond the factors of a marked prime. Even a single such phase has a positive limiting disagreement under every fixed dilation greater than one.

## Quantified phase change

Fix an integer $`s\geq2`$ and constants $`1/3\lt a\lt b\lt1/2`$. For each $`m\in[X,2X)`$, count primes $`p\in(X^a,X^b]`$ that divide $`m`$ for which the tests

```math
v_p\left(\binom{2m}{m}\right)\geq v_p(m),\qquad
v_p\left(\binom{2sm}{sm}\right)\geq v_p(sm)
```

have different truth values. The mean count tends to $`d_s\log(b/a)`$, where

```math
d_s=\begin{cases}1/2&s\text{ even},\\(s-1)/(2s)&s\text{ odd}.\end{cases}
```

To prove this, remove pairs $`(m,p)`$ with $`p^2\mid m`$. They contribute $`o(X)`$ by summing $`X/p^2+1`$ over primes in the band. For large $`X`$ the band also has $`p>s`$, $`p^2<X`$ and $`p^3>4sX`$. There is no units carry because $`p\mid m`$, and there is no carry at level three or higher even for $`sm`$. Thus the tests simply ask whether $`x=\{m/p^2\}`$ and $`\{sx\}`$, respectively, are at least $`1/2`$.

In the occupied units class, residues mod $`p^2`$ have $`x`$ on the equally spaced grid of denominator $`p`$. The disagreement region is a union of $`O(s)`$ intervals. Its Lebesgue measure is twice the measure of the set $`0\leq x\lt1/2`$ with $`\{sx\}\geq1/2`$, by reflection $`x\mapsto1-x`$ outside the endpoints. In $`0\leq sx\lt s/2`$, there are $`\lfloor s/2\rfloor`$ complete unit cells, with half a cell satisfying the condition in each. An additional half-cell when $`s`$ is odd adds no measure. This gives exactly $`d_s`$. The grid fraction is $`d_s+O_s(1/p)`$.

The resulting count for a single prime is $`X(d_s+O_s(1/p))/p+O(p)`$. The total of the $`O(p)`$ terms is $`O(X^{2b})=o(X)`$. Mertens' theorem gives the mean. This calculation concerns a marked prime. It gives no lower bound on the change in the whole governor indicator, since a different prime can prevent both tests from extending to governor membership.

## Keeping several sites fixed in a divisor substitution

At two distinct fixed shifts $`i`$ and $`j`$, consider a deformation that acts by fixed rational dilations at both sites. It takes $`n`$ to $`n'`$ and satisfies

```math
n'+i=r_i(n+i),\qquad n'+j=r_j(n+j).
```

If $`r_i\ne r_j`$, subtraction determines at most one $`n`$ from the two ratios. If the ratios agree, subtraction forces them to be 1 and then $`n'=n`$. Hence an energy argument that holds both site cofactors fixed and varies only finitely many coefficient choices has no nontrivial deformation for a positive proportion of an interval growing without bound. This identifies two separate issues with directly extending the two-site smoothness argument: the carry observable changes under dilation, and a simultaneous fixed-dilation substitution at several sites has no room to vary the base point. A useful extension would need cancellation of phase weights or a transfer that does not keep all the cofactors fixed.
