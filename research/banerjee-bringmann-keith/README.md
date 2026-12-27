# Conjecture 5.2 of Banerjee, Bringmann and Keith

**Status (27 December 2026): complete written proof, computer-assisted. All sections have passed an independent reading, Sections 1 to 3 and 8 by one session and Sections 4 to 7 by another. A third session read the C++ programs. After its comments the thresholds became exact and `phi.py` was added. The run of the revised `rect.cpp` and a short re-reading are pending. Do not cite this as a finished result yet.**

Source: K. Banerjee, K. Bringmann, W. J. Keith, *On a conjecture of Andrews and Bachraoui*, [arXiv:2601.04014v1](https://arxiv.org/abs/2601.04014v1), Section 5. Tracking issue: [#189](https://github.com/1337isnot1337/solved-conjectures/issues/189).

With $G_{k,n}(q)=(q^{2k-1};q^2)_n/(q;q^2)_{n+1}$, the conjecture says that all coefficients of $G_{k,n}-G_{k+1,n-1}$ are nonnegative for $n\ge1$ and $k\ge n+1$. It implies Conjecture 5.1 of the same paper, that every $G_{k,n}$ has nonnegative coefficients.

- [proof.md](proof.md): the proof.
- [small.py](small.py), [rect.cpp](rect.cpp), [low.cpp](low.cpp): the exact finite checks.
- [phi.py](phi.py): the bound for the sum of the smaller residues for a at most 24.
- [cert.py](cert.py): the constants in the estimates, with exact fractions and outward rounded interval values.

## How the proof goes

1. The difference equals $q^{2a+1}\frac{1-q^{2(b-a)}}{1-q}P_{a,b}(q)$ with $a=n$, $b=k-1$ and $P_{a,b}=\prod_{j\lt a}(1-q^{2b+1+2j})/\prod_{j\le a}(1-q^{2j+1})$. It is enough to show that $P_{a,b}$ has nonnegative coefficients for $a\le b$, $(a,b)\ne(2,2)$.
2. For $b\ge a^2+3a$ the series $P_{a,b}$ is the Hilbert series of a graded complete intersection.
3. For $a\le80$ a finite exact computation is enough, because the coefficients satisfy a reciprocity law and are eventually periodic.
4. For $a\ge81$ and $b\lt a^2+3a$ a saddle point estimate with explicit constants shows that the coefficients increase in steps of 3 up to the middle. Reciprocity then gives the upper half.

## Running the checks

```sh
python3 small.py                       # needs a few seconds
g++ -O3 -march=native -std=c++17 -o rect rect.cpp && ./rect 6 80
g++ -O3 -march=native -std=c++17 -o low low.cpp && ./low 81 2631 5264
python3 phi.py                         # a few seconds, needs mpmath
python3 cert.py                        # needs mpmath, about 10 seconds
```

The C++ programs need an x86-64 compiler with `_addcarry_u64`. Each program ends with `ALL OK`, except `small.py`, which prints the single negative case $(a,b)=(2,2)$.

| Check | Result | State |
|---|---|---|
| `small.py` | only $(2,2)$ is negative for $a\le5$ | done |
| `low 81 2631 5264` | 3,255,076 pairs, `ALL OK` | done, in four parts |
| `cert.py` | all five parts `ALL OK` | done |
| `phi.py` | `ALL OK`, largest value 0.3712 at a=6 | done |
| `rect 6 80` | first version `ALL OK` for a up to 50 | revised version pending |
