# Experiments on strong edge coloring

OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 149](https://www.erdosproblems.com/149) · [Issue 339](https://github.com/1337isnot1337/solved-conjectures/issues/339)

These are the exploratory sources for the [degree-five argument](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/erdos-nesetril/degree-five-31.md), the [degree-six draft](https://github.com/1337isnot1337/solved-conjectures/blob/38a390b75452d94b5603e1ad6c0106c8550af0a7/research/erdos-nesetril/degree-six.md) and the [higher-degree experiment](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-nesetril/pair-bounds). Use the checkers linked from those documents for the corresponding claims. Some of the earlier programs here deliberately weaken a test or try a condition that failed.

## Local models

The `models` directory contains successive C++ enumerators and Python programs for grouping their output. The inputs are local graphs with marked edges. For example, to regenerate the witness stream, the first screen and the overlap inputs, run the following in a disposable copy of that directory with a C++20 compiler and Python 3.12.

```sh
g++ -O2 -std=c++20 star9.cpp -o star9
./star9 31 > st931
python3 pc0.py > pci0
python3 filter.py
```

The last command writes `rootsq` and `fullq`. The filter uses a hash of vertex colors to reduce the search, so it cannot certify exhaustiveness. The `glue` programs read models on standard input. The `pc1`, `pc1d` and `pc2` scripts read Python literals from `pci0`. The archived copies use literal parsing to avoid executing input as code.

## Pair counts

The `certificates` directory contains successive linear programs for clique size, loss and support size. Several take the degree and proposed palette size as positional arguments. The `surp` scripts import the generalized helper in the [pair bounds directory](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-nesetril/pair-bounds). Add that directory to `PYTHONPATH` when running those variants. The negative control `negative6.py` replaces the proposed multipliers with zeros. It should reject the first unresolved histogram.

## Relaxations

The `relaxations` directory contains numerical tests of degree and neighborhood constraints. The flag calculations in `flag.py` and `f2.py` import an external module under the local name `pw` for its catalog of configurations. See [Peng and Wu's deposit](https://zenodo.org/records/25143307). Their source and certificate data are excluded from this archive. The linear programs use NumPy and SciPy.
