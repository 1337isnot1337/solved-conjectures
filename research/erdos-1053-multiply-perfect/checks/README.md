# Reproducing the finite checks for Erdős #1053

The archive contains 5,880 rows of multiplier at least three, with 581,104 exact prime powers. The checks use the supplied prime factorizations and verify the divisor-sum identities with integer arithmetic. The compressed archive has SHA-256 `acd1e1e65ff070ef74c5a4ca1ee261c00eb9dc90e614ff1f25943f6e5a47bc4f`. [Flammenkamp’s description](https://wwwhomes.uni-bielefeld.de/achim/mpn.html) · [Compressed archive](https://wwwhomes.uni-bielefeld.de/achim/mpn.gz)

From this directory run the following commands. The matching check uses a C++17 compiler and Boost Graph headers. The small geometric-sum checks use GNU `factor`.

```sh
python archive.py /path/to/mpn.gz --graphs /tmp/erdos-1053-graphs.txt
c++ -std=c++17 -O2 matching.cpp -o /tmp/erdos-1053-matching
/tmp/erdos-1053-matching < /tmp/erdos-1053-graphs.txt
python pell.py
python reciprocal-returns.py
```

The archive verifier checks the single-row deficit and incidence inequalities for every factorization and three selected coprime splits per integer, giving 17,640 split checks. Three rows supply the entire complement. For the shift bound the minimum observed ratio was 4/5 for exponent one, 280/27 for larger odd exponents, and 910/9 for even exponents. The Pell check covers 427 prime-power inputs and 1,175 Chebyshev identities. The separate return-valuation test covers 632 prime-power inputs. These finite checks supplement the written arguments.

For each graph the matching program validates a maximum-cardinality matching using Boost’s checked Edmonds algorithm. Below, a matching covers the maximum possible number by parity if it leaves exactly zero or one vertex unmatched, according to the parity of the vertex count.

| Multiplier | Graphs | Minimum matching size | Maximum matching size | Graphs reaching the parity limit |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 6 | 1 | 3 | 5 |
| 4 | 36 | 2 | 6 | 33 |
| 5 | 65 | 3 | 12 | 55 |
| 6 | 245 | 5 | 18 | 193 |
| 7 | 516 | 9 | 29 | 353 |
| 8 | 1,136 | 16 | 47 | 441 |
| 9 | 2,164 | 29 | 74 | 409 |
| 10 | 1,710 | 54 | 110 | 80 |
| 11 | 2 | 112 | 115 | 0 |
