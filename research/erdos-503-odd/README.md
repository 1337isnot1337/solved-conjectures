# Erdős 503 in even dimensions and a correction for odd dimensions

For the largest size of an isosceles set, the [even-dimensional argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-503-odd/EVEN.md) gives

```math
I(26)=352,\qquad I(34)=596,\qquad I(42)=904.
```

These are partial results for [Erdős 503](https://www.erdosproblems.com/503). The condition on every three points permits equilateral triples. The proof uses a bound for two-distance sets in every dimension $`d\equiv2\pmod8`$ with $`d\ge10`$, under a restriction on the two squared distances.

## Correction, 26 December 2026

Kevin Russell had already obtained the odd-dimensional bounds in our 25 December note. His [Erdős Frontier Atlas submission](https://github.com/techno-optimist/erdos-frontier-atlas/pull/229) merged on 15 December. See the [binary lift](https://github.com/techno-optimist/erdos-frontier-atlas/blob/75c4edcb554f1de1e206795a1b0ded65d9a2493b/experiments/codex-502-equality-20261214/parity/README.md), the [odd-dimensional bounds](https://github.com/techno-optimist/erdos-frontier-atlas/blob/75c4edcb554f1de1e206795a1b0ded65d9a2493b/experiments/codex-502-equality-20261214/parity/parity_odd.md) and the [remaining residue class](https://github.com/techno-optimist/erdos-frontier-atlas/blob/75c4edcb554f1de1e206795a1b0ded65d9a2493b/experiments/codex-502-equality-20261214/parity/parity_three.md). They include every odd maximum from 25 through 45.

The apparent difference in hypotheses disappears after scaling. Let $`B=d(d+1)/2`$. In the range of our odd theorem, $`d=8s+3`$ with $`s\ge1`$, a counterexample would give $`B+2>2d+3`$ points. The [Larman–Rogers–Seidel theorem](https://doi.org/10.1112/blms/9.3.261) forces the squared-distance ratio $`a:b=k:(k+1)`$. Thus $`a=ck`$ and $`b=c(k+1)`$ for an integer $`c`$. The hypothesis $`ab\equiv2\pmod4`$ makes $`c`$ odd and $`k`$ congruent to 1 or 2 modulo four. Rescaling by $`1/\sqrt c`$ gives exactly Russell's case. We have removed the duplicate argument. No odd-dimensional value is claimed here.

The earlier lift uses at most $`r+t+\binom t2`$ coordinates for lattice rank $`r`$ and binary Gram rank $`t`$. In odd dimension $`t\le d-1`$ gives at most $`B`$ coordinates. The even-dimensional problem allows $`r=t=d`$, giving $`B+d`$ instead. This is where the two proofs diverge.

OpenAI Codex worked on the even-dimensional argument for Cinna Davis. The [source comparison and review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-503-odd/REVIEW.md) describe what was checked and the scope of the result.
