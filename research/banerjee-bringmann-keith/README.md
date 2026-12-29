# Conjectures 5.2 and 5.4 of Banerjee, Bringmann and Keith

**Update, 29 December 2026.** Main now carries the reviewed computer-assisted proofs of [Conjectures 5.1 and 5.2](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-q-product-monotonicity/README.md) and [Conjecture 5.4](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-nonnegative-numerators/README.md). The pending checks below describe the earlier snapshot.

**Status on 27 December 2026.**

* **Conjecture 5.2 (and 5.1): complete written proof, computer-assisted, checked.** Three independent sessions have read the proof and the programs, and all finite computations have finished. The publication on `main` is in [pull request 3262](https://github.com/1337isnot1337/solved-conjectures/pull/3262).
* **Conjecture 5.4: complete written proof, computer-assisted, not yet reviewed.** One finite computation (`steps` for a from 46 to 80) is also pending. Do not cite this part as a finished result yet.

Source: K. Banerjee, K. Bringmann, W. J. Keith, *On a conjecture of Andrews and Bachraoui*, [arXiv:2601.04014v1](https://arxiv.org/abs/2601.04014v1), Section 5. Tracking issues: [#189](https://github.com/1337isnot1337/solved-conjectures/issues/189) for Conjecture 5.2 and [#3278](https://github.com/1337isnot1337/solved-conjectures/issues/3278) for Conjecture 5.4.

With $G_{k,n}(q)=(q^{2k-1};q^2)_n/(q;q^2)_{n+1}$, Conjecture 5.2 says that all coefficients of $G_{k,n}-G_{k+1,n-1}$ are nonnegative for $n\ge1$ and $k\ge n+1$. It implies Conjecture 5.1 of the same paper, that every $G_{k,n}$ has nonnegative coefficients. Conjecture 5.4 says that $G_{k,n}=\sum_{j=0}^nz_{k,j}(q)/(1-q^{2j+1})$ with $z_{k,j}$ that have nonnegative coefficients. It also implies Conjecture 5.1.

- [proof.md](proof.md): the proof of Conjecture 5.2.
- [numerators.md](numerators.md): the proof of Conjecture 5.4, with [steps.cpp](steps.cpp), [tails.py](tails.py) and [pairs.json](pairs.json) for its finite part.
- [small.py](small.py), [rect.cpp](rect.cpp), [low.cpp](low.cpp): the exact finite checks.
- [phi.py](phi.py): the bound for the sum of the smaller residues for a at most 24.
- [cert.py](cert.py): the constants in the estimates, with exact fractions and outward rounded interval values.

## How the proof of Conjecture 5.2 goes

1. The difference equals $q^{2a+1}\frac{1-q^{2(b-a)}}{1-q}P_{a,b}(q)$ with $a=n$, $b=k-1$ and $P_{a,b}=\prod_{j\lt a}(1-q^{2b+1+2j})/\prod_{j\le a}(1-q^{2j+1})$. It is enough to show that $P_{a,b}$ has nonnegative coefficients for $a\le b$, $(a,b)\ne(2,2)$.
2. For $b\ge a^2+3a$ the series $P_{a,b}$ is the Hilbert series of a graded complete intersection.
3. For $a\le80$ a finite exact computation is enough, because the coefficients satisfy a reciprocity law and are eventually periodic.
4. For $a\ge81$ and $b\lt a^2+3a$ a saddle point estimate with explicit constants shows that the coefficients increase in steps of 3 up to the middle. Reciprocity then gives the upper half.

## How the proof of Conjecture 5.4 goes

1. The same telescoping sum reduces it to a decomposition of $P_{a,b}$ for $a\lt b$ with denominators $1-q^{2j+1}$, $1\le j\le a$.
2. For large $b$ the complete intersection has a filtration by submodules on which one of the variables is injective. The quotients give the numerators.
3. Otherwise the coefficients increase in steps of 3 up to the middle, by a large amount near the middle. There one can split off the periodic parts for the orders 5, 7, …, $2a+1$, and reciprocity shows that the rest still increases in steps of 3.
4. For 48 small pairs the numerators are listed.

## Running the checks

```sh
python3 small.py                       # needs a few seconds
g++ -O3 -march=native -std=c++17 -o rect rect.cpp && ./rect 6 80
g++ -O3 -march=native -std=c++17 -o low low.cpp && ./low 81 2631 5264
python3 phi.py                         # a few seconds, needs mpmath
g++ -O3 -march=native -std=c++17 -o steps steps.cpp && ./steps 9 80
python3 tails.py                       # about 2 minutes, needs mpmath
python3 cert.py                        # needs mpmath, about 10 seconds
```

The C++ programs need an x86-64 compiler with `_addcarry_u64`. Each program ends with `ALL OK`, except `small.py`, which prints the single negative case $(a,b)=(2,2)$.

| Check | Result | State |
|---|---|---|
| `small.py` | only $(2,2)$ is negative for $a\le5$ | done |
| `low 81 2631 5264` | 3,255,076 pairs, `ALL OK` | done, in four parts |
| `cert.py` | all five parts `ALL OK` | done |
| `phi.py` | `ALL OK`, largest value 0.3712 at a=6 | done |
| `rect 6 80` | `ALL OK`, all 75 values of a | [hosted run](https://github.com/1337isnot1337/solved-conjectures/actions/runs/52094652507/job/161081264682) |
| `tails.py` | 180,258 pairs `ALL OK`, 48 by certificates | done, in parts |
| `steps 9 80` | `ALL OK` for a from 9 to 45 and a=55 | the rest is pending |
