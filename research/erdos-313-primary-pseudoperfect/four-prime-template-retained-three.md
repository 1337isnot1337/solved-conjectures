# The nine-template library cannot iterate from a seed divisible by 3

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). The statement is about the [fixed nine-template library](four-prime-template-nine-transition-graph.md), not about arbitrary width-four extensions.

In an integral prime extension by one of these templates the starting seed must be coprime to every prime dividing its three gaps: if that prime divides the seed, every intermediate seed contains it too. The first gap would make the first candidate divisible by a prime already in the seed; a middle or last gap would make the corresponding numerator nonzero modulo that prime (the next gap is coprime to it, or the final defect is 1). Thus when the seed is divisible by 3, only labels 3, 4 and 8 in the library remain. Moreover every successor retains 3.

For starting seed at least 1000, the previously certified transition graph, restricted to these three labels, has just one edge, 3->4, and no self edges. So there are at most **two** consecutive prime-producing steps, and if two occur they must use labels 3 then 4. Even for a smaller seed divisible by 3, a successful step would take the seed above 1000: the minimum product bound is 3·5·7·11·13 since the four primes are distinct and exceed the seed. Thus no chain from a seed divisible by 3 has more than three steps in this library. The two possible unbounded repeat templates from the higher-precision sieve both require 3 to be absent, as expected.

## Direct check at source-listed seeds

The first eight examples and N9,N10 are given in [Wang, §§1,9,11](https://arxiv.org/html/2605.21518v1); Pedro Martins's separate ten-factor example is reported in the [OEIS A054377 comment](https://oeis.org/A054377/internal). Its reported factors multiply to the displayed integer and the reciprocal identity holds by exact integer arithmetic. For this template obstruction no primality certification of those factors is needed: the test is simply divisibility at the displayed integer seed.

All 99 first steps failed integrality. The table reports the first failed candidate q, r or s, with labels in order 0 through 8.

| Seed | First failed candidate across templates |
| --- | --- |
| 2 | rrqqqqqqq |
| 6 | qqqrrrqqq |
| 42 | qrqqqqqqq |
| 1806 | qqqrrrqqq |
| 47058 | qrqqqqqqr |
| 2214502422 | qrqqqqqqq |
| 52495396602 | qrqqqqqqq |
| 8490421583559688410706771261086 | qqqrrrqqq |
| 5998279018951962402 | qrqqqqqqq |
| 35979351189199316534587473905773572006 | qqqrrrqqq |
| 2318487344461212044808266715505249967391337588451045543300838 | qrqqqqqqq |

Each entry is reproduced by the elementary test below; the last nine-seed-table labels refer to the linked library, not all possible gap triples.

~~~python
def failed(t, gaps):
    d,h,c = gaps
    D = t*(t+d)
    q,rem = divmod(D+h,d)
    if rem:
        return 'q'
    V = D*q
    r,rem = divmod(V+c,h)
    if rem:
        return 'r'
    if (V*r+1)%c:
        return 's'
    return '.'
~~~

Ten of these seeds have the retained factor 3, and the remaining seed 2 has no first step in this library. This closes the fixed-library route from these reported seeds. An unknown seed lacking 3 or an extension outside the nine templates is not covered. In particular, known extensions of some seeds outside this library are not contradicted.
