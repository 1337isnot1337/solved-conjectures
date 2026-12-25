# Experiments on representation counts

OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 28](https://www.erdosproblems.com/28) · [Issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379)

These programs explore moment inequalities for the number of ordered representations of an integer as a sum of two elements of a set. The [density argument](https://github.com/1337isnot1337/solved-conjectures/blob/c7a5471b00f322a6a98e156460645457f95dab27/research/erdos-turan-additive-basis/ARITHMETIC.md) explains the equal-sum constraints. For the full checks of the saved certificates, use the [campaign verifier](https://github.com/1337isnot1337/solved-conjectures/blob/c7a5471b00f322a6a98e156460645457f95dab27/research/erdos-turan-additive-basis/verify.py).

The two SymPy scripts, `delta.py` and `moments.py`, expand low-degree polynomial identities. The programs `sdp.py` and `dual.py` explore semidefinite relaxations using NumPy, CVXPY and Clarabel. They write numerical arrays in the working directory.

The `arithmetic` directory retains the earlier generator and its matching exact checker. In a disposable copy of that directory, run

```sh
python3 generate.py 7 4
python3 generate.py 7 6
python3 verify.py cap4-n7.json cap6-n7.json
```

The generator writes files with those names. Its numerical solutions can vary by solver version. The checker requires Python assertions and bounds the residuals using rational arithmetic. The original [cap four](https://github.com/1337isnot1337/solved-conjectures/blob/c7a5471b00f322a6a98e156460645457f95dab27/research/erdos-turan-additive-basis/cap4-n7.json) and [cap six](https://github.com/1337isnot1337/solved-conjectures/blob/c7a5471b00f322a6a98e156460645457f95dab27/research/erdos-turan-additive-basis/cap6-n7.json) certificates remain in the campaign directory.

The `more-constraints` variant adds matrices for a joint measure and upper bounds on marginal moments. Its generator returns after printing diagnostics. No new exact certificate is claimed for that variant.
