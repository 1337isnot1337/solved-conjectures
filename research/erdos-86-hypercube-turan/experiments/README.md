# Exploratory calculations for Erdős #86

This directory preserves the working code and data behind the three-label and rank-band experiments. Numerical outputs here are exploratory. The exact certificates and their independent verifiers are in the [parent research directory](../wrap-up.md#verification-and-handoff).

- The three-label experiments solve finite linear or semidefinite relaxations and reconstruct candidate rational data. The files beginning with three-label, rooted, triple-dual and reconstruct belong to this route.
- The three-rank experiments generate rooted-moment bounds and feasible states. The four-cube experiments generate and separate candidate marginal columns. The files beginning with band belong to these routes.
- The Boolean-label and lift checks are small finite tests. The three-rank C++ search tests possible middle-rank constructions.
- Run the scripts from this directory so relative inputs and outputs resolve here. The numerical scripts use NumPy and SciPy, with Clarabel for the scripts that import it. The C++ sources can be compiled separately for the relevant host. The numerical searches have different runtimes and are not part of the exact verification commands.

The archive preserves the authored scripts, numerical outputs and experimental solver arrays. It omits locally built executables, installed dependency trees, and downloaded literature and venue caches. The array files retain the original NumPy entries and use ZIP compression.
