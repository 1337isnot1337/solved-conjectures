# Erdős–Graham odd-cycle ratios

[Problem 554](https://www.erdosproblems.com/554) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1454) · [Existing catalogue entry](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-554-odd-cycle-ratios)

For every fixed $`n\ge2`$, does $`R_k(C_{2n+1})/R_k(K_3)`$ tend to zero as $`k`$ grows? The case $`n=2`$ remains open. The [original triangle proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-554-odd-cycle-ratios/triangle.md) gives the limit for all $`n\ge3`$. The [five-cycle upper bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-554-odd-cycle-ratios/five.md) gives

```math
 R_k(C_5)\le 1+10^6 k^4\sqrt{k!}\exp(12\sqrt k).
```

The [alternating records proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-554-odd-cycle-ratios/ALTERNATING.md) gives

```math
 R_k(K_3)\ge (c\sqrt{k/\log k})^k
```

for all sufficiently large $`k`$ and some absolute $`c>0`$. This improves the base by a factor of order $`\sqrt{\log\log k}`$ over [Theorem 1 in Note II of Juan Soriano's project](https://github.com/juankysoriano/erdos-554-adaptive/blob/0311d1481655f82a576c2119fb5b82475e04aa46/paper/iterated.tex). It uses Theorem 2 of that note for large palette differences. The gap between the current bounds for the comparison is still of order $`\sqrt{\log k}`$ in the base.

## Proof history and checks

The [original audit](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-554-odd-cycle-ratios/audit.md) concerns the earlier results [proved in Lean](https://github.com/1337isnot1337/solved-conjectures/pull/2720). For the stronger written bound see the [source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-554-odd-cycle-ratios/ALTERNATING-AUDIT.md) and [finite verifier](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-554-odd-cycle-ratios/verify.py). The [windows argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-554-odd-cycle-ratios/WINDOWS.md) and earlier working notes were intermediate estimates. See the [priority correction](https://github.com/1337isnot1337/solved-conjectures/issues/1454#issuecomment-8113192352).

The [local degree estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-554-odd-cycle-ratios/degrees.md) gives the five-cycle comparison if every vertex sees, in every colour, at least a fixed positive constant times $`1/k`$ of its radius-six ball in one step. The general case need not satisfy that hypothesis.
