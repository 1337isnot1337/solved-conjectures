# Erdős–Graham odd-cycle ratios

[Erdős problem 554](https://www.erdosproblems.com/554) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1454) · [Alternating records](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-554-odd-cycle-ratios/alternating.md) · [Original triangle proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-554-odd-cycle-ratios/triangle.md) · [Five-cycle bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-554-odd-cycle-ratios/five.md) · [Finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-554-odd-cycle-ratios/verify.py)

**Partial results.** For a fixed odd cycle of length at least seven, its Ramsey number divided by the triangle Ramsey number tends to zero as the number of colours grows. The five-cycle case remains open.

## Triangle lower bound

The [alternating records argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-554-odd-cycle-ratios/alternating.md) gives an absolute $`c>0`$ such that for every sufficiently large $`k`$,

```math
 R_k(K_3)\ge\left(c\sqrt{\frac{k}{\log k}}\right)^k.
```

This improves the base by a factor of order $`\sqrt{\log\log k}`$ over [Theorem 1 of Note II in Juan Soriano's project](https://github.com/juankysoriano/erdos-554-adaptive/blob/0311d1481655f82a576c2119fb5b82475e04aa46/paper/iterated.tex). We use its Theorem 2 when two palettes differ in many colours.

A history records when each colour first appears. An outside vertex can guess that time from the preceding history. The two endpoints of an edge in that colour have identical histories until the earlier occurrence, so a guess at that occurrence cannot also hit the later one. For nearby palettes we alternate short records on the two histories. Each record chooses the next prediction schedule on the opposite side. If a schedule fails, the preceding record belongs to a list on which the other player can force a hit. See the [source and review notes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-554-odd-cycle-ratios/alternating-audit.md).

## Odd cycles

The [original triangle bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-554-odd-cycle-ratios/triangle.md) with base $`c\sqrt{k}/(\log k)^3`$ already suffices for

```math
 \lim_{k\to\infty}\frac{R_k(C_{2\ell+1})}{R_k(K_3)}=0
 \qquad\text{for every fixed }\ell\ge3.
```

The additional case there was the seven-cycle. OpenAI had already answered the superexponential growth question in [Erdős 183](https://www.erdosproblems.com/183). For the five-cycle, a [random ordering argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-554-odd-cycle-ratios/five.md) gives

```math
 R_k(C_5)\le 1+10^6 k^4\sqrt{k!}\exp(12\sqrt k).
```

The two current bounds leave a factor of order $`\sqrt{\log k}`$ between their bases.

## Verification

**Lean status:** full for the original triangle and five-cycle bounds and the ratio limit for fixed odd lengths from seven on. The [alternating records supplement](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-554-odd-cycle-ratios/alternating.md) has a reviewed written proof only. See the [formalization scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-554-odd-cycle-ratios/FORMALIZATION.md) and [original audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-554-odd-cycle-ratios/audit.md).

Run `python3 -I -O -B verify.py` in this directory. The [script](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-554-odd-cycle-ratios/verify.py) compares prediction strategies and binary trees on all lists of records of widths $`(4,2,2)`$ and $`(2,3,2)`$. It also checks 987 nonempty lists in the original example, 5,778 pairs and 204,156 triples of a colouring of 108 histories, and the neighbourhood and witness properties on all 13,922 labelled six-vertex graphs without a five-cycle.
